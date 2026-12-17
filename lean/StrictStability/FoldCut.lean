module

public import StrictStability.FoldExpansion

@[expose] public section

/-! Uniform control of the ratio across a cut by a decaying increment estimate. -/

noncomputable section
namespace StrictStability.Fold.Loss
open PowerSeries
variable {K : Type*} [NormedField K]

private theorem coeff_cut {g : PowerSeries K} (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (1/256 : ℝ)^j)
    (k : ℕ) : ‖coeff (k+1) (double g)‖ ≤ (1/32 : ℝ) * (1/8 : ℝ)^k := by
  by_cases hk : 2 ∣ k+1
  · obtain ⟨j, hj⟩ := hk
    cases j with
    | zero => omega
    | succ j =>
      rw [hj, double, coeff_expand_mul]
      apply (hg _).trans
      rw [show k = 2*j+1 by omega, pow_succ, pow_succ, pow_mul]
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/256) (by norm_num : (1/256 : ℝ) ≤ (1/8 : ℝ)^2) j
      linarith
  · rw [double, coeff_expand_of_not_dvd _ _ _ hk, norm_zero]; positivity

private theorem weighted_cut {g : PowerSeries K} (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (1/256 : ℝ)^j)
    (k : ℕ) : 2^(k+1)*‖coeff (k+1) (double g)‖ ≤ (1/16 : ℝ) * (1/4 : ℝ)^k := by
  refine (mul_le_mul_of_nonneg_left (coeff_cut hg k) (by positivity : (0:ℝ) ≤ 2^(k+1))).trans ?_
  rw [pow_succ, show (1/4:ℝ) = 2*(1/8) by norm_num, mul_pow]
  exact le_of_eq (by ring)

private theorem geo (n : ℕ) : ∑ i ∈ Finset.range n, (1/4 : ℝ)^(n-i) ≤ 2 := by
  have h := geometric_half n
  rw [Finset.sum_range_succ] at h
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1/2) (n-i))).trans ?_
  linarith [show 0 ≤ (1/2:ℝ)^(n-n) by positivity]

private theorem ratio_sum (Q : ℕ → K) (n : ℕ)
    (h : ∀ i < n, ‖Q (i+1)-Q i‖ ≤ 1/4*(1/2 : ℝ)^i) (k : ℕ) (hk : k ≤ n) :
    ‖Q n-Q k‖ ≤ 1/2*((1/2:ℝ)^k-(1/2:ℝ)^n) := by
  induction n, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ht := norm_add_le (Q (n+1)-Q n) (Q n-Q k)
    rw [sub_add_sub_cancel] at ht
    rw [pow_succ (1/2:ℝ) n]
    linarith [h n (by omega), ih (fun i hi => h i (by omega))]

private theorem sum_early {g : PowerSeries K} (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (1/256 : ℝ)^j)
    (z : ℕ → K) (hz : ∀ i j, i ≤ j → ‖z i‖ ≤ 2^(j-i)*‖z j‖)
    (w : ℕ → K) (hw : ∀ j, 1 ≤ 2^j*‖w j‖) (n m : ℕ) :
    ‖∑ i ∈ Finset.range n, z i * coeff (n+(m+1)-i) (double g)‖ ≤
      1/8*(1/2:ℝ)^m * (‖z n‖*‖w (m+1)‖) := by
  refine (norm_sum_le _ _).trans ?_
  let B := ‖z n‖*‖w (m+1)‖
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1/4:ℝ)^(n-i) * (1/16*(1/2:ℝ)^m * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h₁ : ‖z i‖ ≤ 2^(n-i+m+1)*B := by
        refine (hz i n hi'.le).trans ?_
        have h := mul_le_mul_of_nonneg_left (hw (m+1)) (by positivity : (0:ℝ) ≤ 2^(n-i)*‖z n‖)
        unfold B
        rw [show n-i+m+1 = n-i+(m+1) by omega, pow_add]
        linarith
      rw [norm_mul, show n+(m+1)-i = n-i+m+1 by omega]
      refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans ?_
      have h₂ := mul_le_mul_of_nonneg_right (weighted_cut hg (n-i+m)) hB
      rw [pow_add (1/4:ℝ)] at h₂
      have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1/4:ℝ) ≤ 1/2) m) (by positivity : 0 ≤ (1/4:ℝ)^(n-i)*B)
      linarith
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      change _ ≤ _ * B
      linarith [mul_le_mul_of_nonneg_right (geo n) (by positivity : 0 ≤ 1/16*(1/2:ℝ)^m*B)]

private theorem sum_recent {g : PowerSeries K} (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (1/256 : ℝ)^j)
    (w : ℕ → K) (hw : ∀ i j, i ≤ j → ‖w i‖ ≤ 2^(j-i)*‖w j‖) (Q : ℕ → K) (m : ℕ)
    (h : ∀ i < m, ‖Q (i+1)-Q i‖ ≤ 1/4*(1/2 : ℝ)^i) :
    ‖∑ i ∈ Finset.range (m+1), (Q m-Q i)*w i*coeff (m+1-i) (double g)‖ ≤
      1/16*(1/2:ℝ)^m*‖w (m+1)‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), (1/2:ℝ)^(m-i) * (1/32*(1/2:ℝ)^m*‖w (m+1)‖) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h₁ : ‖Q m-Q i‖ ≤ 1/2*(1/2:ℝ)^i := by
        linarith [ratio_sum Q m h i (by omega), show 0 < (1/2:ℝ)^m by positivity]
      have h₂ := hw i (m+1) hi'.le
      rw [show m+1-i = m-i+1 by omega] at h₂ ⊢
      rw [norm_mul, norm_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
        (norm_nonneg _)).trans ?_
      have h₃ := mul_le_mul_of_nonneg_right (weighted_cut hg (m-i))
        (by positivity : 0 ≤ (1/2:ℝ)^i*‖w (m+1)‖)
      rw [show (1/4 : ℝ) = 1/2*(1/2) by norm_num, mul_pow] at h₃
      have he : (1/2:ℝ)^m = (1/2:ℝ)^(m-i)*(1/2:ℝ)^i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [he]
      linarith
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right (geometric_half m)
        (by positivity : 0 ≤ 1/32*(1/2:ℝ)^m*‖w (m+1)‖)]


theorem ratios {g : PowerSeries K} (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (1/256 : ℝ)^j)
    (hg₀ : constantCoeff g = 1) (x : ℕ → K) (hx : ∀ i, ‖x i‖ = 1) :
    let z := fun i => coeff i (signedSeries g x)
    (∀ i, z i ≠ 0) ∧ ∀ i j, i ≤ j → ‖z i‖ ≤ 2^(j-i)*‖z j‖ := by
  let z := fun i => coeff i (signedSeries g x)
  have h (j : ℕ) : 0 < ‖z j‖ ∧ |‖z (j+1)‖ - ‖z j‖| ≤ 128*(1/4096:ℝ)*‖z j‖ :=
    consecutive_bound (by norm_num) (by norm_num) hg₀ (by norm_num; exact hg) hx j
  refine ⟨fun i => norm_pos_iff.mp (h i).1, fun i j hij => ?_⟩
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hh : ‖z j‖ ≤ 2*‖z (j+1)‖ := by linarith [(abs_le.mp (h j).2).1, (h j).1]
    rw [show j+1-i = j-i+1 by omega, pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left hh (by positivity))

private theorem cut_eq {g : PowerSeries K} (hg₀ : constantCoeff g = 1)
    (x y : ℕ → K) (n : ℕ) (hxy : ∀ i, x (n+i) = y i)
    (Q : ℕ → K) (hQ : ∀ i, coeff (n+i) (signedSeries g x) = Q i * coeff n (signedSeries g x) * coeff i (signedSeries g y))
    (m : ℕ) :
    let z := fun i => coeff i (signedSeries g x)
    let w := fun i => coeff i (signedSeries g y)
    (Q (m+1)-Q m)*(z n*w (m+1)) = z n *
      (∑ i ∈ Finset.range (m+1), (Q m-Q i)*w i*coeff (m+1-i) (double g)) -
      ∑ i ∈ Finset.range n, z i * coeff (n+(m+1)-i) (double g) := by
  let z := fun i => coeff i (signedSeries g x)
  let w := fun i => coeff i (signedSeries g y)
  have hz := (solves_iff hg₀).mp (signedSeries_solves hg₀ x) (n+(m+1))
  have hw := (solves_iff hg₀).mp (signedSeries_solves hg₀ y) (m+1)
  rw [rhs_succ] at hw
  rw [Finset.sum_range_add, hQ (m+1), ← add_assoc n m 1, rhs_succ, add_assoc n m 1, hxy, hQ m] at hz
  have he (i : ℕ) : coeff (n+i) (signedSeries g x) * coeff (n+(m+1)-(n+i)) (double g) =
      z n * (Q i*w i*coeff (m+1-i) (double g)) := by
    rw [hQ, Nat.add_sub_add_left]; unfold z w; ring
  simp only [he, ← Finset.mul_sum] at hz
  have he' (i : ℕ) : (Q m-Q i)*w i*coeff (m+1-i) (double g) =
      Q m*(w i*coeff (m+1-i) (double g)) - Q i*w i*coeff (m+1-i) (double g) := by ring
  dsimp only
  change (Q (m+1)-Q m)*(z n*w (m+1)) = z n *
    (∑ i ∈ Finset.range (m+1), (Q m-Q i)*w i*coeff (m+1-i) (double g)) - _
  simp only [he', Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold z w at *
  linear_combination hz - Q m * coeff n (signedSeries g x) * hw

theorem cut_ratio {g : PowerSeries K} (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (1/256 : ℝ)^j)
    (hg₀ : constantCoeff g = 1) (x y : ℕ → K) (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1)
    (n : ℕ) (hxy : ∀ i, x (n+i) = y i) (m : ℕ) :
    ‖coeff (n+m) (signedSeries g x) / (coeff n (signedSeries g x)*coeff m (signedSeries g y)) - 1‖ ≤ 1/2 := by
  let z := fun i => coeff i (signedSeries g x)
  let w := fun i => coeff i (signedSeries g y)
  let Q := fun i => z (n+i) / (z n*w i)
  obtain ⟨hz,hz'⟩ := ratios hg hg₀ x hx
  obtain ⟨hw,hw'⟩ := ratios hg hg₀ y hy
  have hw₀ : w 0 = 1 := by
    have h := (solves_iff hg₀).mp (signedSeries_solves hg₀ y) 0
    simpa [w] using h
  have hw₁ (i : ℕ) : 1 ≤ 2^i * ‖w i‖ := by
    have hh : ‖w 0‖ ≤ 2^(i-0)*‖w i‖ := hw' 0 i (by omega)
    simpa [hw₀] using hh
  have hQ (i : ℕ) : z (n+i) = Q i * z n * w i := by
    unfold Q; rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (hz _) (hw _))]
  have hstep (k : ℕ) : ‖Q (k+1)-Q k‖ ≤ 1/4*(1/2 : ℝ)^k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have h₀ : 0 < ‖z n*w (k+1)‖ := norm_pos_iff.mpr (mul_ne_zero (hz _) (hw _))
      apply le_of_mul_le_mul_right _ h₀
      rw [← norm_mul, cut_eq hg₀ x y n hxy Q hQ k]
      refine (norm_sub_le ..).trans ?_
      rw [norm_mul, norm_mul (z n)]
      have hrecent := mul_le_mul_of_nonneg_left (sum_recent hg w hw' Q k ih) (norm_nonneg (z n))
      have hearly := sum_early hg z hz' w hw₁ n k
      have hnn : 0 ≤ (1/2:ℝ)^k*‖z n‖*‖w (k+1)‖ := by positivity
      unfold z w at *
      linarith
  have hq : Q 0 = 1 := by unfold Q; rw [hw₀, mul_one, Nat.add_zero, div_self (hz _)]
  have ht := ratio_sum Q m (fun i _ => hstep i) 0 (by omega)
  rw [hq, pow_zero] at ht
  change ‖Q m - 1‖ ≤ 1/2
  linarith [show 0 ≤ (1/2:ℝ)^m by positivity]

end StrictStability.Fold.Loss