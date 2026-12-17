module

public import StrictStability.Recurrence

@[expose] public section

/-! Norm growth, strict stability, and two-sided critical witnesses. -/

open Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] (A : α → Matrix ι ι ℝ)

def ProductBound (D : ℝ) : Prop := ∀ w, ‖wordProd A w‖ ≤ D

def Extremal (x : ℤ → α) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i n, c ≤ ‖wordProd A (block x i n)‖

theorem factor_lower {D : ℝ} (hd : 0 < D) (hb : ProductBound A D) (a b c : List α)
    {r : ℝ} (hr : r ≤ ‖wordProd A (a ++ b ++ c)‖) :
    r / D ^ 2 ≤ ‖wordProd A b‖ := by
  rw [div_le_iff₀ (by positivity : 0 < D ^ 2)]
  rw [wordProd_append, wordProd_append] at hr
  calc
    r ≤ _ := hr
    _ ≤ ‖wordProd A c‖ * ‖wordProd A b * wordProd A a‖ := norm_mul_le _ _
    _ ≤ D * (‖wordProd A b‖ * D) := mul_le_mul (hb c)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb a) (norm_nonneg _)))
      (norm_nonneg _) hd.le
    _ = _ := by ring

variable [Fintype α] [Nonempty α]

theorem jsr_lt_one_iff : jsr A < 1 ↔ ∃ n : ℕ, 0 < n ∧ maxNorm A n < 1 := by
  constructor
  · intro h
    obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_jsr A).eventually (gt_mem_nhds h))).exists
    refine ⟨n, hn, ?_⟩
    by_contra! hn'
    exact (not_lt.mpr (Real.one_le_rpow hn' (by positivity))) he
  · rintro ⟨n, hn, h⟩
    exact (jsr_le_root A hn).trans_lt (Real.rpow_lt_one (maxNorm_nonneg A n) h (by positivity))

theorem maxNorm_tendsto_zero (h : jsr A < 1) : Tendsto (maxNorm A) atTop (𝓝 0) := by
  obtain ⟨q, hq, hq'⟩ := exists_between h
  have hq₀ := (jsr_nonneg A).trans hq.le
  refine squeeze_zero' (Eventually.of_forall (maxNorm_nonneg A)) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq')
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_jsr A).eventually (gt_mem_nhds hq)]
    with n hn he
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (maxNorm_nonneg A n) _) (le_of_lt he) n
  rw [← Real.rpow_mul_natCast (maxNorm_nonneg A n), one_div, inv_mul_cancel₀ (by positivity :
    (n : ℝ) ≠ 0), Real.rpow_one] at hpow
  exact hpow

theorem jsr_le_one_of_bounded {D : ℝ} (hd : 0 < D) (hb : ProductBound A D) : jsr A ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => D ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hd.ne' (b := 0)).tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_tendsto_of_tendsto' (tendsto_jsr A) ht fun n => ?_
  obtain ⟨w, _, hw⟩ := maxNorm_attained A n
  exact Real.rpow_le_rpow (maxNorm_nonneg A n) (hw.le.trans (hb w)) (by positivity)

theorem critical_of_long_products {D : ℝ} (hd : 0 < D) (hb : ProductBound A D)
    {c : ℝ} (hc : 0 < c) (hl : ∀ N : ℕ, ∃ w, N ≤ w.length ∧ c ≤ ‖wordProd A w‖) : jsr A = 1 := by
  refine le_antisymm (jsr_le_one_of_bounded A hd hb) (le_of_not_gt fun h => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((maxNorm_tendsto_zero A h).eventually (gt_mem_nhds hc))
  obtain ⟨w, hw, hw'⟩ := hl N
  exact (not_lt.mpr (hw'.trans (le_maxNorm A w))) (hN w.length hw)

/-- A single length-maximizing word supplies the same lower bound on every factor. -/
theorem critical_witness {D : ℝ} (hd : 1 ≤ D) (hb : ProductBound A D) (h : jsr A = 1) :
    ∃ x : ℤ → α, (∀ i n, 1 / D ^ 2 ≤ ‖wordProd A (block x i n)‖) ∧ UniformlyRecurrent x := by
  apply recurrent_of_long_words (fun w => 1 / D ^ 2 ≤ ‖wordProd A w‖)
  intro n
  obtain ⟨w, hw, he⟩ := maxNorm_attained A (n + 1)
  have hm : 1 ≤ maxNorm A (n + 1) := le_of_not_gt fun hlt =>
    (ne_of_lt ((jsr_lt_one_iff A).mpr ⟨_, Nat.succ_pos n, hlt⟩)) h
  refine ⟨w.take n, by simp [hw], fun a b c habc => ?_⟩
  apply factor_lower A (lt_of_lt_of_le zero_lt_one hd) hb a b (c ++ w.drop n)
  rw [← List.append_assoc, ← habc, List.take_append_drop, ← he]
  exact hm

theorem critical_iff_recurrent_extremal {D : ℝ} (hd : 1 ≤ D) (hb : ProductBound A D) :
    jsr A = 1 ↔ ∃ x : ℤ → α, UniformlyRecurrent x ∧ Extremal A x := by
  have hD := lt_of_lt_of_le zero_lt_one hd
  constructor
  · intro h
    obtain ⟨x, hx, hu⟩ := critical_witness A hd hb h
    exact ⟨x, hu, _, by positivity, hx⟩
  · rintro ⟨x, _, c, hc, hx⟩
    exact critical_of_long_products A hD hb hc fun N => ⟨block x 0 N, by simp, hx _ _⟩

end StrictStability
