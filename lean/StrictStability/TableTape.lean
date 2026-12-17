module

public import StrictStability.TableMachine
public import Mathlib.Data.Fintype.Prod


@[expose] public section

/-! Local simulation of a one-sided tape by marked intervals in the dyadic rows. -/

namespace StrictStability.Table
namespace Tape

variable {D C : Type}

/-- The alphabet includes the head state and the permanent origin bit. -/
structure Rule (D C : Type) where
  sentinel : C
  blank : C
  input : Bool → D → C
  update : C → C → C → C
  command : C → Option Bool
  stop : C → Bool

structure Site (D C : Type) where
  out : D
  hist : D
  root : Bool
  first : Bool
  last : Bool
  start : Bool
  finish : Bool
  load : Bool
  prev : C
  now : C
  next : C

instance [Finite D] [Finite C] : Finite (Site D C) :=
  Finite.of_injective (fun s : Site D C =>
    ((s.out, s.hist), (s.root, s.first, s.last), (s.start, s.finish, s.load), (s.prev, s.now, s.next)))
    (by rintro ⟨⟩ ⟨⟩ he; simp only [Prod.mk.injEq] at he; grind)

variable (M : Rule D C)

def Local (s : Site D C) : Prop :=
  s.root = false ∧ (s.first → s.start ∧ s.prev = M.sentinel) ∧
  (s.last → s.finish ∧ s.next = M.blank) ∧ M.stop s.now = false ∧
  ∀ b ∈ M.command s.now, s.load = b

def Across (s t : Site D C) : Prop :=
  s.load = t.load ∧ s.finish = t.start ∧
  (s.finish = false → s.prev = t.prev ∧ s.now = t.now ∧ s.next = t.next) ∧
  (s.finish = true → s.now = t.prev ∧ s.next = t.now)

def Horizontal (s t : Site D C) : Prop :=
  s.root = false → Local M s ∧ (s.last = false → Across s t)

/-- A new load turns each site into one input cell. An ordinary step instead
copies each interval's updated central content onto both children. -/
def replacement (s : Site D C) : C :=
  if s.load then M.input s.first s.hist else M.update s.prev s.now s.next

def Left (s t : Site D C) : Prop :=
  t.hist = s.hist ∧
    (s.root = false → t.root = false ∧ t.first = s.first ∧ t.last = false ∧
      t.start = (s.load || s.start) ∧ t.finish = s.last ∧ t.now = replacement M s)

def Right (s t : Site D C) : Prop :=
  t.hist = s.out ∧ t.root = false ∧
    (s.root = true → t.first ∧ t.last ∧ t.load) ∧
    (s.root = false → t.first = false ∧ t.last = s.last ∧ t.start = s.last ∧
      t.finish = (s.load || s.finish) ∧ t.now = (if s.last then M.blank else replacement M s))

def table : Table (Site D C) D where
  root s := s.root = true
  next := Horizontal M
  left := Left M
  right := Right M
  output := Site.out

variable {M} {z : ℕ → Site D C}

theorem history (h : (table M).Solution z) : History (fun j => (z j).out) (fun j => (z j).hist) :=
  ⟨fun j => (h.2 j).2.1.1, fun j => (h.2 j).2.2.1⟩

theorem nonroot (h : (table M).Solution z) {j : ℕ} (hj : 0 < j) : (z j).root = false := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases he : j % 2 = 0
    · have hh := ((h.2 (j/2)).2.1.2 (ih (j/2) (by omega) (by omega))).1
      rwa [show 2*(j/2) = j by omega] at hh
    · have hh := (h.2 (j/2)).2.2.2.1
      rwa [show 2*(j/2)+1 = j by omega] at hh

theorem local_at (h : (table M).Solution z) {j : ℕ} (hj : 0 < j) : Local M (z j) :=
  ((h.2 j).1 (nonroot h hj)).1

theorem initial (h : (table M).Solution z) :
    (z 1).first ∧ (z 1).last ∧ (z 1).load := (h.2 0).2.2.2.2.1 h.1

/-- Child relations alone determine both row boundaries. -/
theorem boundaries (h : (table M).Solution z) (r j : ℕ) (hl : 2^r ≤ j) (hu : j < 2^(r+1)) :
    ((z j).first = true ↔ j = 2^r) ∧ ((z j).last = true ↔ j+1 = 2^(r+1)) := by
  induction r generalizing j with
  | zero =>
    have hj : j = 1 := by simp at hl hu; omega
    rw [hj]; simp [(initial h).1, (initial h).2.1]
  | succ r ih =>
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    simp only [pow_succ] at hl hu ⊢
    obtain ⟨hf, ht⟩ := ih (j/2) (by omega) (by rw [pow_succ]; omega)
    rw [pow_succ] at ht
    have hn := nonroot h (show 0 < j/2 by omega)
    by_cases he : j % 2 = 0
    · obtain ⟨_, he₁, he₂, _⟩ := (h.2 (j/2)).2.1.2 hn
      rw [show 2*(j/2) = j by omega] at he₁ he₂
      rw [he₁, he₂, hf]
      simp only [Bool.false_eq_true, false_iff]; constructor <;> omega
    · obtain ⟨he₁, he₂, _⟩ := (h.2 (j/2)).2.2.2.2.2 hn
      rw [show 2*(j/2)+1 = j by omega] at he₁ he₂
      rw [he₁, he₂, ht]
      simp only [Bool.false_eq_true, false_iff]; constructor <;> omega

theorem across (h : (table M).Solution z) (r j : ℕ) (hl : 2^r ≤ j) (hu : j+1 < 2^(r+1)) :
    Across (z j) (z (j+1)) := by
  have hj := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2:ℕ))) hl
  exact ((h.2 j).1 (nonroot h hj)).2 (Bool.eq_false_iff.mpr fun he =>
    hu.ne ((boundaries h r j hl (by omega)).2.mp he))

theorem common_load (h : (table M).Solution z) (r j : ℕ) (hl : 2^r ≤ j) (hu : j < 2^(r+1)) :
    (z j).load = (z (2^r)).load := by
  induction j, hl using Nat.le_induction with
  | base => rfl
  | succ j hl ih => exact (across h r j hl hu).1.symm.trans (ih (by omega))

theorem last_blank (h : (table M).Solution z) (r : ℕ) :
    let t := z (2^(r+2)-1)
    t.start = true ∧ t.finish = true ∧ t.now = M.blank := by
  let j := 2^(r+1)-1
  have hp : 0 < 2^r := Nat.pow_pos (by decide)
  have hl : 2^r ≤ j := by unfold j; rw [pow_succ]; omega
  have hu : j+1 = 2^(r+1) := by unfold j; rw [pow_succ]; omega
  have hj := lt_of_lt_of_le hp hl
  have he := (boundaries h r j hl (by omega)).2.mpr hu
  have hf := (local_at h hj).2.2.1 he
  obtain ⟨_, _, hs, hf', hn⟩ := (h.2 j).2.2.2.2.2 (nonroot h hj)
  have hh : 2^(r+2)-1 = 2*j+1 := by rw [pow_succ _ (r+1)]; omega
  simp only [hh, hs, hf', hn, he, hf.1, Bool.or_true, ↓reduceIte, and_self]

end Tape
end StrictStability.Table


