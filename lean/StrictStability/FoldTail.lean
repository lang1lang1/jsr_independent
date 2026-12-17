module

public import StrictStability.FoldLayer

@[expose] public section

/-! Finite-word induction for the fifth-order tail; the scale changes only on clean words. -/

noncomputable section
namespace StrictStability.Fold.Loss

abbrev Tail := ℕ → ℝ → IntervalValue

def Small (s : ℝ) := 0 < s ∧ s ≤ 1/2^200

theorem Small.sq {s : ℝ} (hs : Small s) : Small (s^2) := by
  obtain ⟨h,h'⟩ := hs
  exact ⟨by positivity, by nlinarith [mul_nonneg h.le (show 0 ≤ 1-s by linarith)]⟩

/-- The inequalities for the remainder involve only single cuts, short words,
and one application of the exact decimation identity to a clean interval. -/
structure TailEstimates (pos : Bool) (R : Tail) : Prop where
  short : ∀ j s, Small s → ∀ x a n, n < 8 → -(2^70*s^5) ≤ R j s x a n
  cut : ∀ j s, Small s → ∀ x a n k, k ≤ n →
    R j s x a k + R j s x (a+k) (n-k) - 2^70*s^5 ≤ R j s x a n
  peel : ∀ j s, Small s → ∀ x a n, 8 ≤ n → Clean x a n →
    ∃ y m, m < n ∧ Sparse y 0 m ∧
      R (j+1) (s^2) y 0 m + higher pos (s^2) y 0 m - 2^74*s^5 ≤ R j s x a n

theorem small_budget {s : ℝ} (hs : Small s) : 2^77*s^5 ≤ s^4 := by
  have hs' : 2^77*s ≤ 1 := by linarith [hs.2]
  linear_combination s^4 * hs'

theorem tail_bound {pos : Bool} {R : Tail} (h : TailEstimates pos R)
    (j : ℕ) (s : ℝ) (hs : Small s) (x : Signs) (a : ℤ) (n : ℕ) :
    -(2^76*s^5 + 2^77*s^5*numFaults x a n) ≤ R j s x a n := by
  induction n using Nat.strong_induction_on generalizing j s x a with
  | h n ih =>
    have hs₀ := hs.1
    have h₅ : 0 ≤ s^5 := by positivity
    by_cases hg : Clean x a n
    · rw [faults_clean hg, mul_zero, add_zero]
      by_cases hn : n < 8
      · linarith [h.short j s hs x a n hn, show 0 < s^5 by positivity]
      obtain ⟨y,m,hm,hsp,hpeel⟩ := h.peel j s hs x a n (by omega) hg
      have ht := ih m hm (j+1) (s^2) hs.sq y 0
      have hl := sparse_higher pos hsp hs.sq.1.le hs.sq.2
      have hNN : 0 ≤ numFaults y 0 m := by unfold numFaults; positivity
      have hpay := mul_le_mul_of_nonneg_right (small_budget hs.sq) hNN
      have h₁ : s ≤ 1/2 := by linarith [hs.2]
      have h₂ : s^5 ≤ 1/2 := (pow_le_of_le_one hs₀.le (by linarith) (by decide : 5 ≠ 0)).trans h₁
      have h₃ : 0 ≤ (s^2)^4*numFaults y 0 m := by positivity
      linear_combination hpeel + ht + hl + hpay + h₃ + 2^76*s^5*h₂ + 480*s^5*h₁ +
        (2^74-240) * h₅
    · obtain ⟨k,hk,hk',hcount⟩ := split_faults hg
      have h₁ := ih k hk' j s hs x a
      have h₂ := ih (n-k) (by omega) j s hs x (a+k)
      have hcut := h.cut j s hs x a n k hk'.le
      linear_combination hcut + h₁ + h₂ + 2^77*s^5*hcount +
        (2^76-2^70) * h₅

/-- The per-defect lower bound for the remaining polynomial dominates the cost
of the discarded tails, with one absolute correction for the two ends. -/
theorem loss_of_tail {pos : Bool} {R : Tail} (h : TailEstimates pos R)
    (j : ℕ) (s : ℝ) (hs : Small s) (B : IntervalValue)
    (hpoly : ∀ x a n, layer pos s x a n + R j s x a n - 2^70 ≤ -Real.log (B x a n)) :
    LossEstimate B := by
  have hs₀ := hs.1
  refine ⟨s^4, 540+2^70+2^76*s^5, by positivity, fun x a n F hF => ?_⟩
  have hsub : F ⊆ faults x a n := fun i hi => mem_faults.mpr (hF i hi)
  have hcard : (F.card : ℝ) ≤ numFaults x a n := by unfold numFaults; exact_mod_cast Finset.card_le_card hsub
  have hNN : 0 ≤ numFaults x a n := by unfold numFaults; positivity
  linear_combination hpoly x a n + layer_bound pos x a n hs.1.le hs.2 +
    tail_bound h j s hs x a n + numFaults x a n * small_budget hs + s^4 * hcard

end StrictStability.Fold.Loss
