module

public import StrictStability.ReaderSynchronized
public import StrictStability.FoldWindows
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! How independent choices on type C force all data centers and layer codes. -/

namespace StrictStability.Reader

open Fold

abbrev Center := ℕ → ℤ

def point (c : Center) (j : ℕ) (k : ℤ) := c (j+1) + 2^j * (2*k+1)

structure Around (x : Signs) (c : Center) : Prop where
  zero : c 0 = 0
  digit : ∀ j, c (j+1) = c j ∨ c (j+1) = c j + 2^j
  flip : ∀ j k, x (point c j k) ≠ x (point c j (k+1))

theorem around_iff (x : Signs) : Paperfolding x ↔ ∃ c, Around x c := by
  have he (k : ℤ) : 2*(k+1)+1 = 2*k+3 := by omega
  constructor
  · rintro ⟨c, h0, h⟩
    exact ⟨c, h0, fun j => (h j).1, fun j k => by simpa only [point, he] using (h j).2 k⟩
  · rintro ⟨c, h⟩
    exact ⟨c, h.zero, fun j => ⟨h.digit j, fun k => by simpa only [point, he] using h.flip j k⟩⟩

variable {x y u v : Signs} {c d a b : Center}

private theorem eq_of_both_ne : ∀ s t w : Bool, s ≠ t → t ≠ w → s = w := by decide

theorem Around.repeat (hx : Around x c) (j : ℕ) (k l : ℤ) :
    x (point c j (k+2*l)) = x (point c j k) := by
  have step (p : ℤ) : x (point c j (p+2)) = x (point c j p) :=
    by simpa only [show p+1+1 = p+2 by omega] using (eq_of_both_ne _ _ _ (hx.flip j p) (hx.flip j (p+1))).symm
  induction l using Int.induction_on with
  | zero => simp
  | succ l ih => rw [show k+2*(↑l+1) = k+2*l+2 by omega, step, ih]
  | pred l ih => rw [← step, show k+2*(-↑l-1)+2 = k+2*(-↑l) by omega, ih]

theorem Around.residue (hx : Around x c) {r s : ℕ} (h : r ≤ s) :
    (2:ℤ)^r ∣ c s - c r := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ s hr ih =>
    rcases hx.digit s with he | he
    · rwa [he]
    · rw [he, add_sub_right_comm]; exact dvd_add ih (pow_dvd_pow _ hr)

private theorem first_difference (hx : Around x c) (hy : Around y d) (h : c ≠ d) :
    ∃ j, c j = d j ∧ c (j+1) ≠ d (j+1) := by
  by_contra! hn
  exact h (funext fun j => by induction j with
    | zero => rw [hx.zero, hy.zero]
    | succ j ih => exact hn j ih)

/-- Away from its center the sign of a paperfolding is locally constant. -/
theorem Around.frozen (hx : Around x c) (hu : Around u a) (hne : c ≠ a) :
    ∃ N, ∀ j ≥ N, ∀ k l, u (point c j k) = u (point c j l) := by
  obtain ⟨r, he, hn⟩ := first_difference hx hu hne
  obtain ⟨t, ht⟩ : ∃ t, c (r+1) = point a r t := by
    rcases hx.digit r with h | h <;> rcases hu.digit r with g | g
    · exact (hn (by rw [h, g, he])).elim
    · exact ⟨-1, by rw [point, h, g, he]; ring⟩
    · exact ⟨0, by rw [point, h, g, he]; ring⟩
    · exact (hn (by rw [h, g, he])).elim
  refine ⟨r+2, fun j hj k l => ?_⟩
  have hs (m : ℤ) : (2:ℤ)^(r+1) ∣ point c j m - c (r+1) := by
    rw [point, add_sub_right_comm]
    exact dvd_add (hx.residue (by omega)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  obtain ⟨p, hp⟩ := hs l
  obtain ⟨q, hq⟩ : (2:ℤ)^(r+2) ∣ point c j k - point c j l := by
    unfold point
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _
  have hl : point c j l = point a r (t+p) := by
    rw [ht, pow_succ] at hp
    unfold point at hp ⊢
    linear_combination hp
  have hk : point c j k = point a r (t+p+2*q) := by
    rw [hl, pow_succ, pow_succ] at hq
    unfold point at hq ⊢
    linear_combination hq
  rw [hk, hl, hu.repeat]

/-- A reference and data track with the same center have a constant ratio on each layer. -/
theorem Around.ratio (hx : Around x c) (hu : Around u c) (j : ℕ) (k : ℤ) :
    mulSign (x (point c j k)) (u (point c j k)) = mulSign (x (point c j 0)) (u (point c j 0)) := by
  have step (m : ℤ) : mulSign (x (point c j (m+1))) (u (point c j (m+1))) =
      mulSign (x (point c j m)) (u (point c j m)) := by
    exact (by decide : ∀ p q r s : Bool, p ≠ q → r ≠ s → mulSign q s = mulSign p r)
      _ _ _ _ (hx.flip j m) (hu.flip j m)
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [step, ih]
  | pred k ih => rw [← step (-↑k-1), sub_add_cancel, ih]




/-- Every sufficiently deep layer is constant on each of the two odd residues,
even for an auxiliary track whose center has not yet been identified. -/
theorem Around.deep (hx : Around x c) (hu : Around u a) :
    ∃ N, ∀ j ≥ N, ∀ k l, u (point c j (k+2*l)) = u (point c j k) := by
  by_cases he : c = a
  · subst a
    exact ⟨0, fun j _ => hu.repeat j⟩
  obtain ⟨N, hn⟩ := hx.frozen hu he
  exact ⟨N, fun j hj k l => hn j hj (k+2*l) k⟩

/-- Every prescribed pair of odd residues occurs on type C and passes the bit comparison. -/
def Coincide (x u y v : Signs) (c d : Center) : Prop :=
  ∀ (j : ℕ) (k l : ℤ), ∃ p q : ℤ,
    mulSign (x (point c j (k+2*p))) (u (point c j (k+2*p))) =
    mulSign (y (point d j (l+2*q))) (v (point d j (l+2*q)))

theorem Coincide.symm (h : Coincide x u y v c d) : Coincide y v x u d c := by
  intro j k l
  obtain ⟨p,q,he⟩ := h j l k
  exact ⟨q,p,he.symm⟩

theorem Coincide.center (h : Coincide x u y v c d) (hx : Around x c) (hu : Around u a)
    (hy : Around y d) (hv : Around v b) : c = a := by
  by_contra hn
  obtain ⟨N, hN⟩ := hx.frozen hu hn
  obtain ⟨M, hM⟩ := hy.deep hv
  let j := max N M
  have hf (k : ℤ) : mulSign (x (point c j k)) (u (point c j 0)) =
      mulSign (y (point d j 0)) (v (point d j 0)) := by
    obtain ⟨p,q,he⟩ := h j k 0
    rwa [hx.repeat, hN j (le_max_left _ _) _ 0, hy.repeat, hM j (le_max_right _ _)] at he
  have inj : ∀ a b c : Bool, mulSign a c = mulSign b c → a = b := by decide
  exact hx.flip j 0 (inj _ _ _ ((hf 0).trans (hf (0+1)).symm))

/-- A single bit of the label is recovered at every depth, on both axes. -/
theorem Coincide.common (h : Coincide x u y v c d) (hx : Around x c) (hu : Paperfolding u)
    (hy : Around y d) (hv : Paperfolding v) :
    ∃ bit : ℕ → Bool, ∀ j k,
      mulSign (x (point c j k)) (u (point c j k)) = bit j ∧
      mulSign (y (point d j k)) (v (point d j k)) = bit j := by
  obtain ⟨a, ha⟩ := (around_iff u).mp hu
  obtain ⟨b, hb⟩ := (around_iff v).mp hv
  have hca := h.center hx ha hy hb
  have hdb := h.symm.center hy hb hx ha
  subst a b
  refine ⟨fun j => mulSign (x (point c j 0)) (u (point c j 0)), fun j k => ⟨hx.ratio ha j k, ?_⟩⟩
  obtain ⟨p,q,he⟩ := h j 0 0
  exact (hy.ratio hb j k).trans (((hy.ratio hb j _).symm.trans he.symm).trans (hx.ratio ha j _))

/-- Combining the bit positions yields the common codeword on each layer. -/
theorem common_codes {n : ℕ} {u v : Fin n → Signs} (hx : Around x c) (hy : Around y d)
    (hu : ∀ i, Paperfolding (u i)) (hv : ∀ i, Paperfolding (v i))
    (h : ∀ i, Coincide x (u i) y (v i) c d) :
    ∃ code : ℕ → Fin n → Bool, ∀ j k,
      (fun i => mulSign (x (point c j k)) (u i (point c j k))) = code j ∧
      (fun i => mulSign (y (point d j k)) (v i (point d j k))) = code j := by
  choose bit hb using fun i => (h i).common hx (hu i) hy (hv i)
  exact ⟨fun j i => bit i j, fun j k =>
    ⟨funext fun i => (hb i j k).1, funext fun i => (hb i j k).2⟩⟩

end StrictStability.Reader
