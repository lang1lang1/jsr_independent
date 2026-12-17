module

public import StrictStability.Factors

@[expose] public section

/-! Bounds for the ordinary powers and arbitrary marked products of the clock. -/

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Clock

/-- The two triangular blocks have the same geometric sum. -/
def powers (t : ℝ) (m : ℕ) : Mat :=
  !![b t ^ m, 0, 0, 0, 0;
     0, (1/2)^m, (1/2)^m * t * F t m, 0, 0;
     0, 0, (1/2)^m * b t ^ m, 0, 0;
     0, 0, 0, (1/4)^m, (1/4)^m * F t m;
     0, 0, 0, 0, (1/4)^m * b t ^ m]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem power_formula (t : ℝ) (m : ℕ) : M t ^ m = powers t m := by
  induction m with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [powers, F, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ', ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, powers, mul_apply, Fin.sum_univ_succ, F_succ, pow_succ] <;> ring

private theorem scaled_sum {t r : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (m : ℕ) : r^m * F t m ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [F]
  obtain ⟨hf, hf'⟩ := F_bounds ht hu hm
  have hpow : (m : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (1/2 : ℝ)^m * (2 : ℝ)^m :=
      mul_le_mul (pow_le_pow_left₀ hr hr' m) (hf'.trans hpow) hf.le (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

private theorem unit_mul {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    u * v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hu.1 hv.1, (mul_le_mul hu.2 hv.2 hv.1 zero_le_one).trans (by norm_num)⟩

theorem power_entries {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (m : ℕ) :
    M t ^ m ∈ (Set.Icc (0 : ℝ) 1).matrix := by
  obtain ⟨hb, hb'⟩ := b_bounds ht hu
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : b t ^ m ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hb.le _, pow_le_one₀ hb.le hb'⟩
  have h2 : (1/2 : ℝ)^m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have h4 : (1/4 : ℝ)^m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hf2 : (1/2 : ℝ)^m * t * F t m ∈ Set.Icc (0 : ℝ) 1 := by
    rw [mul_right_comm]
    exact unit_mul (scaled_sum ht hu (by norm_num) le_rfl m) ⟨ht, by linarith⟩
  have hf4 := scaled_sum ht hu (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num) m
  rw [power_formula, Set.mem_matrix]
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact h0 | exact h1 | exact h2 | exact h4 | exact hf2 | exact hf4 |
      exact unit_mul h2 h1 | exact unit_mul h4 h1

/-- One Euclidean operator bound works on the entire parameter interval. -/
theorem powers_bounded : ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∀ n : ℕ, ‖M t ^ n‖ ≤ D := by
  have h : IsCompact ((Set.Icc (0 : ℝ) 1).matrix : Set Mat) := isCompact_Icc.matrix
  obtain ⟨C, hc⟩ := h.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  exact ⟨max 1 C, le_max_left _ _, fun t ht hu n =>
    (hc _ (power_entries ht hu n)).trans (le_max_right _ _)⟩

/-- At positive input the geometric sum converges to `1/t²`. -/
theorem F_tendsto {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    Tendsto (F t) atTop (𝓝 (1 / t^2)) := by
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one (b_bounds ht.le hu).1.le
    (show b t < 1 by unfold b; nlinarith)
  have h := (hb.const_sub 1).div_const (t^2)
  rw [sub_zero] at h
  apply h.congr
  intro n
  rw [geom, sub_sub_cancel, mul_div_cancel_right₀ _ (by positivity : t^2 ≠ 0)]

theorem power_decay {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    Tendsto (fun n : ℕ => M t ^ n) atTop (𝓝 0) := by
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one (b_bounds ht.le hu).1.le
    (show b t < 1 by unfold b; nlinarith)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have h4 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
  have hf := F_tendsto ht hu
  have h2f := (h2.mul_const t).mul hf
  have h4f := h4.mul hf
  have h2b := h2.mul hb
  have h4b := h4.mul hb
  simp only [zero_mul] at h2f h4f h2b h4b
  simp_rw [power_formula]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact tendsto_const_nhds | exact hb | exact h2 | exact h4 | exact h2f | exact h4f |
      exact h2b | exact h4b

def product (t : ℝ) := wordProd (fun mark => edge mark t)

theorem product_append (t : ℝ) (w v : List Bool) : product t (w ++ v) = product t v * product t w :=
  wordProd_append _ _ _

@[simp] theorem product_singleton (t : ℝ) (a : Bool) : product t [a] = edge a t := by
  simp [product, wordProd]

@[simp] theorem product_unmarked (t : ℝ) (m : ℕ) :
    product t (List.replicate m false) = M t ^ m := by
  simp [product, wordProd, edge, List.prod_replicate]

/-- After the first mark the only extra factor is the product of the internal readouts. -/
theorem product_form {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (w : List Bool) :
    (∃ m : ℕ, product t w = M t ^ m) ∨
      ∃ (a b : ℕ) (c : ℝ), c ∈ Set.Icc (0 : ℝ) 1 ∧ product t w = c • (M t ^ a * P * M t ^ b) := by
  induction w using List.reverseRecOn with
  | nil => exact .inl ⟨0, by simp [product]⟩
  | append_singleton w mark ih =>
    rw [product_append, product_singleton]
    rcases ih with ⟨m, hm⟩ | ⟨a, d, c, hc, hw⟩
    · rw [hm]
      cases mark with
      | false => exact .inl ⟨m + 1, (pow_succ' (M t) m).symm⟩
      | true =>
        refine .inr ⟨0, m + 1, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        simp [edge, pow_succ', mul_assoc]
    · rw [hw, Matrix.mul_smul]
      cases mark with
      | false =>
        refine .inr ⟨a + 1, d, c, hc, ?_⟩
        simp [edge, pow_succ', mul_assoc]
      | true =>
        refine .inr ⟨0, d, c * readout t (a+1), unit_mul hc (readout_range ht hu (Nat.succ_pos a)), ?_⟩
        simp only [edge, ↓reduceIte, ← mul_assoc, pow_zero, one_mul]
        rw [mul_assoc P (M t), ← pow_succ', reset, Matrix.smul_mul, smul_smul]

theorem products_bounded : ∃ C : ℝ, 1 ≤ C ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∀ w : List Bool, ‖product t w‖ ≤ C := by
  obtain ⟨D, hd, hb⟩ := powers_bounded
  have hd0 : 0 ≤ D := by linarith
  refine ⟨max D (D * ‖P‖ * D), hd.trans (le_max_left _ _), ?_⟩
  intro t ht hu w
  rcases product_form ht hu w with ⟨m, hm⟩ | ⟨a, d, c, hc, hw⟩
  · rw [hm]
    exact (hb t ht hu m).trans (le_max_left _ _)
  · rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hc.2) (le_trans ?_ (le_max_right _ _))
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb t ht hu a) (norm_nonneg _)))
      (hb t ht hu d) (norm_nonneg _) (by positivity))

end StrictStability.Clock

