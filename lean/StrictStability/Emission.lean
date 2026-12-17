module

public import StrictStability.ReaderReduction
public import StrictStability.FoldWindows

@[expose] public section

/-! Expansion of a two-sided edge path by nonempty words. -/

open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {α : Type*} (f : α → List Bool) (x : ℤ → α)

def Emits (y : ℤ → Bool) : Prop :=
  ∃ p : ℤ → ℤ, ∀ i, p (i+1) = p i + (f (x i)).length ∧ block y (p i) (f (x i)).length = f (x i)

def Expanded (i : ℤ) (n : ℕ) := (block x i n).flatMap f

@[simp] theorem expanded_zero (i : ℤ) : Expanded f x i 0 = [] := by simp [Expanded, block]

theorem expanded_succ (i : ℤ) (n : ℕ) :
    Expanded f x i (n+1) = Expanded f x i n ++ f (x (i+n)) := by
  simp [Expanded, block_add, show ∀ j, block x j 1 = [x j] by intro j; simp [block, List.ofFn_succ]]

theorem expanded_cons (i : ℤ) (n : ℕ) :
    Expanded f x i (n+1) = f (x i) ++ Expanded f x (i+1) n := by
  rw [Nat.add_comm, Expanded, block_add]
  simp [Expanded, show block x i 1 = [x i] by simp [block, List.ofFn_succ]]

def offset (i : ℤ) : ℤ := if 0 ≤ i then (Expanded f x 0 i.toNat).length
  else -((Expanded f x i (-i).toNat).length : ℤ)

theorem offset_succ (i : ℤ) : offset f x (i+1) = offset f x i + (f (x i)).length := by
  by_cases h : 0 ≤ i
  · simp only [offset, ite_eq_left h, ite_eq_left (by omega : 0 ≤ i+1), show (i+1).toNat = i.toNat+1 by omega,
      expanded_succ, zero_add, Int.toNat_of_nonneg h, List.length_append, Nat.cast_add]
  · have h₁ : (-i).toNat = (-(i+1)).toNat + 1 := by omega
    by_cases he : i+1 = 0
    · have hi : i = -1 := by omega
      subst i
      simp [offset, expanded_cons]
    · simp only [offset, ite_eq_right h, ite_eq_right (by omega : ¬ 0 ≤ i+1), h₁, expanded_cons, List.length_append]
      omega

variable {f x} {p : ℤ → ℤ} {y : ℤ → Bool}

theorem offset_cover (hf : ∀ a, 0 < (f a).length)
    (hp : ∀ i, p (i+1) = p i + (f (x i)).length) (j : ℤ) :
    ∃ i, p i ≤ j ∧ j < p (i+1) := by
  have hm : Monotone (fun i => p i - i) := monotone_int_of_le_succ fun i => by
    have := hp i
    have := hf (x i)
    omega
  have hb : ∃ b, ∀ i, p i ≤ j → i ≤ b := by
    refine ⟨max 0 (j-p 0), fun i hi => ?_⟩
    by_cases h : 0 ≤ i
    · have := hm h; dsimp at this; omega
    · omega
  have he : ∃ i, p i ≤ j := by
    refine ⟨min 0 (j-p 0), ?_⟩
    have := hm (min_le_left 0 (j-p 0)); dsimp at this; omega
  obtain ⟨i, h, h'⟩ := Int.exists_greatest_of_bdd hb he
  exact ⟨i, h, lt_of_not_ge fun hc => by have := h' (i+1) hc; omega⟩

theorem exists_emission (hf : ∀ a, 0 < (f a).length) (x : ℤ → α) : ∃ y, Emits f x y := by
  let p := offset f x
  have hp : ∀ i, p (i+1) = p i + (f (x i)).length := offset_succ f x
  have hm : StrictMono p := strictMono_int_of_lt_succ fun i => by rw [hp]; simp [hf]
  choose a ha hb using offset_cover hf hp
  have h (j : ℤ) : (j - p (a j)).toNat < (f (x (a j))).length := by
    have := hb j; rw [hp] at this; have := hf (x (a j)); omega
  let y : ℤ → Bool := fun j => (f (x (a j)))[(j - p (a j)).toNat]'(h j)
  refine ⟨y, p, fun i => ⟨hp i, ?_⟩⟩
  conv => rhs; rw [← List.ofFn_get (f (x i))]
  unfold block
  congr 1
  funext l
  have he : a (p i + l.val) = i := by
    have ha' := ha (p i + l.val)
    have hb' := hb (p i + l.val)
    have h₁ : p i + l.val < p (i+1) := by rw [hp]; omega
    have h₂ := hm.lt_iff_lt.mp (lt_of_le_of_lt ha' h₁)
    have h₃ := hm.lt_iff_lt.mp (lt_of_le_of_lt (show p i ≤ p i + l.val by omega) hb')
    omega
  simp [y, he]

theorem emission_window (hp : ∀ i, p (i+1) = p i + (f (x i)).length ∧
    block y (p i) (f (x i)).length = f (x i)) (i : ℤ) (n : ℕ) :
    p (i+n) = p i + (Expanded f x i n).length ∧
    block y (p i) (Expanded f x i n).length = Expanded f x i n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, (hp (i+n)).1, expanded_succ, List.length_append,
      block_add, ih.2, ← ih.1, (hp (i+n)).2, Nat.cast_add, ih.1, add_assoc]
    exact ⟨rfl, rfl⟩

theorem expanded_length (hf : ∀ a, 0 < (f a).length) (i : ℤ) (n : ℕ) :
    n ≤ (Expanded f x i n).length := by
  induction n with
  | zero => omega
  | succ n ih => rw [expanded_succ, List.length_append]; have := hf (x (i+n)); omega

theorem block_slice (z : ℤ → Bool) (i : ℤ) (n m l : ℕ) (h : n + m ≤ l) :
    ((block z i l).drop n).take m = block z (i+n) m := by
  let r := l - (n + m)
  rw [show l = n + m + r by unfold r; omega, block_add, block_add]
  simp [List.append_assoc]

theorem Emits.uniform [Fintype α] [Nonempty α] (h : Emits f x y) (hf : ∀ a, 0 < (f a).length)
    (hr : UniformlyRecurrent x) : UniformlyRecurrent y := by
  obtain ⟨p, hp⟩ := h
  let M := Finset.univ.sup' Finset.univ_nonempty (fun a => (f a).length)
  have hm (a : α) : (f a).length ≤ M := Finset.le_sup' (fun b => (f b).length) (Finset.mem_univ a)
  have hs (i : ℤ) (n : ℕ) : p i ≤ p (i+n) ∧ p (i+n) ≤ p i + (n * M : ℕ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, (hp _).1, Nat.succ_mul]
      have := hm (x (i+n)); omega
  intro j m
  obtain ⟨i, hi, _⟩ := offset_cover hf (fun k => (hp k).1) j
  let n := (j-p i).toNat
  have hj : p i + n = j := by unfold n; omega
  obtain ⟨L, hL⟩ := hr i (n+m)
  refine ⟨M + L*M + n, fun b => ?_⟩
  obtain ⟨a, ha, ha'⟩ := offset_cover hf (fun k => (hp k).1) b
  obtain ⟨k, hk, hk', he⟩ := hL (a+1)
  have hpk := hs (a+1) (k-(a+1)).toNat
  rw [show a+1+↑(k-(a+1)).toNat = k by omega] at hpk
  have hmul := Nat.mul_le_mul_right M (show (k-(a+1)).toNat ≤ L by omega)
  have hpa : p (a+1) ≤ p a + M := by rw [(hp a).1]; have := hm (x a); omega
  refine ⟨p k + n, by omega, by omega, ?_⟩
  have he' : Expanded f x k (n+m) = Expanded f x i (n+m) := by simp only [Expanded, he]
  have hw := (emission_window hp k (n+m)).2
  rw [he', ← (emission_window hp i (n+m)).2] at hw
  have heq : block y (p k) (Expanded f x i (n+m)).length = block y (p i) (Expanded f x i (n+m)).length := by
    simpa only [block_length] using hw
  rw [← hj, ← block_slice y (p k) n m _ (expanded_length (x := x) hf i (n+m)),
    ← block_slice y (p i) n m _ (expanded_length (x := x) hf i (n+m)), heq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Bool → Matrix ι ι ℝ)

def emitted (f : α → List Bool) (a : α) := wordProd A (f a)

theorem emitted_word (f : α → List Bool) (w : List α) :
    wordProd (emitted A f) w = wordProd A (w.flatMap f) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change wordProd _ ([a] ++ w) = wordProd A ((a :: w).flatMap f)
    rw [wordProd_append, List.flatMap_cons, wordProd_append, ih]
    simp [emitted, wordProd]

theorem Emits.extremal (h : Emits f x y) (hf : ∀ a, 0 < (f a).length)
    {C : ℝ} (hc : 0 < C) (hb : ProductBound A C) : Extremal (emitted A f) x ↔ Extremal A y := by
  obtain ⟨p, hp⟩ := h
  constructor
  · rintro ⟨c, hc', hl⟩
    refine ⟨c / C^2, by positivity, fun j n => ?_⟩
    obtain ⟨i, hi, _⟩ := offset_cover hf (fun k => (hp k).1) j
    let a := (j - p i).toNat
    let l := (Expanded f x i (a+n)).length
    have ht : a+n ≤ l := expanded_length hf i (a+n)
    have he := hl i (a+n)
    rw [emitted_word] at he
    change c ≤ ‖wordProd A (Expanded f x i (a+n))‖ at he
    have hw : block y (p i) l = Expanded f x i (a+n) := (emission_window hp i _).2
    have hj : p i + a = j := by unfold a; omega
    rw [← hw, show l = a + n + (l-(a+n)) by omega, block_add, block_add, hj] at he
    exact factor_lower A hc hb _ _ _ he
  · rintro ⟨c, hc', hl⟩
    refine ⟨c, hc', fun i n => ?_⟩
    rw [emitted_word]
    have he := hl (p i) (Expanded f x i n).length
    rw [(emission_window hp i n).2] at he
    exact he

end StrictStability
