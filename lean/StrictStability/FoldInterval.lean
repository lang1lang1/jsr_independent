module

public import StrictStability.FoldTraces

@[expose] public section

/-! Endpoint corrections for the polynomial loss on a finite interval. -/

noncomputable section
namespace StrictStability.Fold.Loss

private theorem six (a b c d e f : Bool) :
    bad a b c d e f = 0 ↔
    ((a ∨ c ∨ e) ∧ (¬a ∨ ¬c ∨ ¬e) ∧ ¬b ∧ ¬d ∧ ¬f) ∨
    ((b ∨ d ∨ f) ∧ (¬b ∨ ¬d ∨ ¬f) ∧ ¬a ∧ ¬c ∧ ¬e) := by
  revert a b c d e f
  decide +kernel

def forward (x : Signs) (a : ℤ) : Word := fun i => x (a+i)

theorem good_iff (x : Signs) (a : ℤ) : defect (forward x a) 0 = 0 ↔ Good x a := by
  have hh (i : ℕ) : d (forward x a) i = true ↔ hit x (a+i) := by
    simp [d, forward, hit, add_assoc]
  rw [defect, six]
  simp only [hh, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one, zero_add, add_zero]
  constructor
  · intro h
    have h' (b : ℤ) (hb : b = a ∨ b = a+1)
        (h₁ : hit x b ∨ hit x (b+2) ∨ hit x (b+4))
        (h₂ : ¬hit x b ∨ ¬hit x (b+2) ∨ ¬hit x (b+4))
        (h₃ : ∀ k, a ≤ k → k < a+6 → hit x k → b%2 = k%2) : Good x a := by
      have hi : ∃ i, a ≤ i ∧ i < a+6 ∧ hit x i ∧ i%2 = b%2 := by
        rcases h₁ with h | h | h
        · exact ⟨b, by omega, by omega, h, rfl⟩
        · exact ⟨b+2, by omega, by omega, h, by omega⟩
        · exact ⟨b+4, by omega, by omega, h, by omega⟩
      have hj : ∃ j, a ≤ j ∧ j < a+6 ∧ ¬hit x j ∧ j%2 = b%2 := by
        rcases h₂ with h | h | h
        · exact ⟨b, by omega, by omega, h, rfl⟩
        · exact ⟨b+2, by omega, by omega, h, by omega⟩
        · exact ⟨b+4, by omega, by omega, h, by omega⟩
      obtain ⟨i, hi, hi', hu, he⟩ := hi
      obtain ⟨j, hj, hj', hv, he'⟩ := hj
      exact ⟨i, j, hi, hi', hj, hj', hu, hv, by omega, fun k hk hk' hhit => he.trans (h₃ k hk hk' hhit)⟩
    rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩ | ⟨h₁,h₂,h₃,h₄,h₅⟩
    · refine h' a (.inl rfl) h₁ h₂ ?_
      intro k hk hk' hhit
      by_contra hn
      have : k = a+1 ∨ k = a+3 ∨ k = a+5 := by omega
      rcases this with rfl | rfl | rfl <;> contradiction
    · rw [show a+3 = a+1+2 by omega, show a+5 = a+1+4 by omega] at h₁ h₂
      refine h' (a+1) (.inr rfl) h₁ h₂ ?_
      intro k hk hk' hhit
      by_contra hn
      have : k = a ∨ k = a+2 ∨ k = a+4 := by omega
      rcases this with rfl | rfl | rfl <;> contradiction
  · rintro ⟨i, j, hi, hi', hj, hj', hu, hv, he, hp⟩
    by_cases h : i%2 = a%2
    · left
      refine ⟨?_, ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
      · have : i = a ∨ i = a+2 ∨ i = a+4 := by omega
        rcases this with rfl | rfl | rfl <;> tauto
      · have : j = a ∨ j = a+2 ∨ j = a+4 := by omega
        rcases this with rfl | rfl | rfl <;> tauto
      · have := hp _ (by omega) (by omega) hh; omega
      · have := hp _ (by omega) (by omega) hh; omega
      · have := hp _ (by omega) (by omega) hh; omega
    · right
      refine ⟨?_, ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
      · have : i = a+1 ∨ i = a+3 ∨ i = a+5 := by omega
        rcases this with rfl | rfl | rfl <;> tauto
      · have : j = a+1 ∨ j = a+3 ∨ j = a+5 := by omega
        rcases this with rfl | rfl | rfl <;> tauto
      · have := hp _ (by omega) (by omega) hh; omega
      · have := hp _ (by omega) (by omega) hh; omega
      · have := hp _ (by omega) (by omega) hh; omega

def P (pos : Bool) (x : Word) (s : ℝ) := polynomial pos x (coeff3 pos x) (coeff4 pos x) s

def W (pos : Bool) (x : Word) (i : ℕ) : ℝ :=
  (c pos : ℝ) * (bit (d x (i+4)) + 2/5 * ((pairs x i : ℝ) + 2 * pairs x (i+1) +
    3 * pairs x (i+2) + 4 * pairs x (i+3)))

def correction (pos : Bool) (x : Word) (s : ℝ) (i : ℕ) : ℝ :=
  s^2 * W pos x i + s^3 * U pos x i + s^4 * V pos x i

theorem finite_second (pos : Bool) (x : Word) (i : ℕ) :
    (second pos x i : ℝ) = W pos x (i+1) - W pos x i + (c pos : ℝ) * (2/5) * count x i := by
  have he : count x i = pairs x i + pairs x (i+1) + pairs x (i+2) +
      pairs x (i+3) + pairs x (i+4) := rfl
  rw [he, second, W, W]
  push_cast
  ring

theorem local_bound (pos : Bool) (x : Word) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2^200) (i : ℕ) :
    correction pos x s (i+1) - correction pos x s i + 2*s^4*defect x i ≤ P pos x s i := by
  have h := (expansion pos x).2
  have hu : U pos x (i+1) - U pos x i - 2^26*count x i ≤ coeff3 pos x i :=
    cubic_bound pos (d x i) (d x (i+1)) (d x (i+2)) (d x (i+3)) (d x (i+4))
      (x (i+5)) (x (i+6)) (x (i+7)) _ (h.third i) (h.lower3 i)
  have hv : V pos x (i+1) - V pos x i + 2*defect x i - 2^34*count x i ≤ coeff4 pos x i :=
    fourth_bound pos (d x i) (d x (i+1)) (d x (i+2)) (d x (i+3)) (d x (i+4))
      (d x (i+5)) _ (h.fourth i) (h.lower4 i)
  have hu' : (U pos x (i+1) : ℝ) - U pos x i - 2^26*count x i ≤ coeff3 pos x i := by exact_mod_cast hu
  have hv' : (V pos x (i+1) : ℝ) - V pos x i + 2*defect x i - 2^34*count x i ≤ coeff4 pos x i := by exact_mod_cast hv
  have hc : 2 ≤ (c pos : ℝ) := by cases pos <;> norm_num [c]
  have hsmall : 0 ≤ (c pos : ℝ)*(2/5) - 2^26*s - 2^34*s^2 := by
    nlinarith [mul_nonneg hs (show 0 ≤ 1-s by linarith)]
  have hn : (0:ℝ) ≤ count x i := by
    have hb (a : Bool) : 0 ≤ bit a := by cases a <;> decide
    unfold count pairCount
    exact_mod_cast add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (hb _) (hb _))
      (mul_nonneg (hb _) (hb _))) (mul_nonneg (hb _) (hb _))) (mul_nonneg (hb _) (hb _)))
      (mul_nonneg (hb _) (hb _))
  rw [P, polynomial, finite_second, correction, correction]
  linear_combination s^3 * hu' + s^4 * hv' + s^2 * (count x i : ℝ) * hsmall

theorem interval_bound (pos : Bool) (x : Word) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2^200) (n : ℕ) :
    correction pos x s n - correction pos x s 0 + 2*s^4*(∑ i ∈ Finset.range n, defect x i : ℤ) ≤
      ∑ i ∈ Finset.range n, P pos x s i := by
  have h := Finset.sum_le_sum (s := Finset.range n) fun i _ => local_bound pos x hs hs' i
  rwa [Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.mul_sum, ← Int.cast_sum] at h

end StrictStability.Fold.Loss
