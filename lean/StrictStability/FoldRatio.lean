module

public import StrictStability.FoldReverse

@[expose] public section

/-! A direct estimate of consecutive scalar entries using the dilated coefficients. -/

noncomputable section
namespace StrictStability.Fold
open PowerSeries
variable {K : Type*} [NormedField K] {g : PowerSeries K} {x : ℕ → K}

theorem geometric_half (n : ℕ) : ∑ i ∈ Finset.range (n+1), (1/2 : ℝ)^(n-i) ≤ 2 := by
  have h := Finset.sum_range_reflect (fun i => (1/2 : ℝ)^i) (n+1)
  rw [Nat.add_sub_cancel] at h
  rw [h]
  have he := geom_sum_mul (1/2 : ℝ) (n+1)
  linarith [show 0 ≤ (1/2 : ℝ)^(n+1) by positivity]

theorem dilated_bound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/256)
    (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (16*u)^j) (k : ℕ) :
    ‖coeff (k+1) (double g)‖ ≤ 64*u*(1/4 : ℝ)^k := by
  by_cases hk : 2 ∣ k+1
  · obtain ⟨j, hj⟩ := hk
    cases j with
    | zero => omega
    | succ j =>
      rw [hj, double, coeff_expand_mul]
      apply (hg _).trans
      rw [show k = 2*j+1 by omega, pow_succ, pow_succ, pow_mul]
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 16*u) (by linarith : 16*u ≤ (1/4 : ℝ)^2) j
      nlinarith [mul_le_mul_of_nonneg_right hp hu]
  · rw [double, coeff_expand_of_not_dvd _ _ _ hk, norm_zero]
    positivity

theorem consecutive_bound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/256)
    (h₀ : constantCoeff g = 1) (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (16*u)^j)
    (hx : ∀ i, ‖x i‖ = 1) (n : ℕ) :
    let z := signedSeries g x
    0 < ‖coeff n z‖ ∧
    |‖coeff (n+1) z‖ - ‖coeff n z‖| ≤ 128*u*‖coeff n z‖ := by
  let z := signedSeries g x
  have hrec := (solves_iff h₀).mp (signedSeries_solves h₀ x)
  have step (m : ℕ) (hb : ∀ i ≤ m, ‖coeff i z‖ ≤ 2^(m-i) * ‖coeff m z‖) :
      |‖coeff (m+1) z‖ - ‖coeff m z‖| ≤ 128*u*‖coeff m z‖ := by
    have hr : coeff (m+1) z - x (m+1) * coeff m z =
        -(∑ i ∈ Finset.range (m+1), coeff i z * coeff (m+1-i) (double g)) := by
      unfold z
      rw [hrec, rhs_succ, sub_right_comm, sub_self, zero_sub]
    have h := abs_norm_sub_norm_le (coeff (m+1) z) (x (m+1) * coeff m z)
    rw [norm_mul, hx, one_mul, hr, norm_neg] at h
    refine h.trans ((norm_sum_le _ _).trans ?_)
    calc
      _ ≤ ∑ i ∈ Finset.range (m+1), (1/2 : ℝ)^(m-i) * (64*u*‖coeff m z‖) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, show m+1-i = m-i+1 by omega]
        refine (mul_le_mul (hb i hi') (dilated_bound hu hu' hg _) (norm_nonneg _) (by positivity)).trans ?_
        rw [show (1/2 : ℝ) = 2*(1/4) by norm_num, mul_pow]
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply (mul_le_mul_of_nonneg_right (geometric_half m) (by positivity : 0 ≤ 64*u*‖coeff m z‖)).trans
        exact le_of_eq (by ring)
  have inductionBound (m : ℕ) : 0 < ‖coeff m z‖ ∧ ∀ i ≤ m, ‖coeff i z‖ ≤ 2^(m-i)*‖coeff m z‖ := by
    induction m with
    | zero =>
      have hz := hrec 0
      simp only [rhs_zero, Finset.range_zero, Finset.sum_empty, sub_zero] at hz
      simp only [z, hz, norm_one, zero_lt_one, Nat.le_zero, Nat.sub_eq_zero_of_le (Nat.zero_le _), pow_zero, mul_one, true_and]
      intro i hi
      rw [hi, hz, norm_one]
    | succ m ih =>
      have hl := (abs_le.mp (step m ih.2)).1
      have hd : ‖coeff m z‖ ≤ 2 * ‖coeff (m+1) z‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hu' ih.1.le]
      refine ⟨by linarith [ih.1], fun i hi => ?_⟩
      by_cases him : i ≤ m
      · rw [show m+1-i = m-i+1 by omega, pow_succ, mul_assoc]
        exact (ih.2 i him).trans (mul_le_mul_of_nonneg_left hd (by positivity))
      · rw [show i = m+1 by omega, Nat.sub_self, pow_zero, one_mul]
  exact ⟨(inductionBound n).1, step n (inductionBound n).2⟩




private theorem log_consecutive {a b u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1/256)
    (h : |b-a| ≤ 128*u*a) : |Real.log b - Real.log a| ≤ 512*u := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  have hb : a ≤ 2*b := by nlinarith [mul_le_mul_of_nonneg_right hu' ha.le]
  have hb' : 0 < b := by linarith
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : x-y ≤ 512*u*y) :
      Real.log x - Real.log y ≤ 512*u := by
    rw [← Real.log_div hx.ne' hy.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hy]
    linarith
  refine abs_sub_le_iff.mpr ⟨aux hb' ha ?_, aux ha hb' ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg hu (show 0 ≤ 2*b-a by linarith)]

theorem entry_ratio {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/256)
    (h₀ : constantCoeff g = 1) (hg : ∀ j : ℕ, ‖coeff j g‖ ≤ (16*u)^j)
    (hx : ∀ i, ‖x i‖ = 1) (n : ℕ) :
    entry g x n ≠ 0 ∧ |Real.log ‖entry g x (n+1)‖ - Real.log ‖entry g x n‖| ≤ 512*u := by
  have hp (k : ℕ) : ‖entry g x k‖ = ‖coeff k (signedSeries g x)‖ := by
    simp [entry, prefixSign, norm_prod, hx]
  have h := consecutive_bound hu hu' h₀ hg hx n
  rw [← norm_pos_iff, hp, hp]
  exact ⟨h.1, log_consecutive h.1 hu hu' h.2⟩

omit [NormedField K] in
theorem reverse_range (x : ℕ → K) (n : ℕ) :
    ((List.range n).map (fun j => x (j+1))).reverse =
      (List.range n).map (fun j => x (n-j)) := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp only [List.length_reverse, List.length_map, List.length_range] at hi hi'
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range]
  congr 1
  omega

end StrictStability.Fold

