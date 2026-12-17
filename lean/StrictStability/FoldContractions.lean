module

public import StrictStability.FoldMean

@[expose] public section

/-! Zero mean growth excludes every cylinder carrying a strict contraction. -/

open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Bool → Matrix ι ι ℝ)
    (μ : Measure Signs) [IsProbabilityMeasure μ]

private theorem mean_penalty (h : MeasurePreserving shiftOne μ μ) {D : ℝ} (hd : 1 ≤ D)
    (hb : ProductBound A D) (hne : ∀ w, wordProd A w ≠ 0) (n m : ℕ) :
    mean A μ (n*m) ≤ Real.log D + m * ∫ x, penalty A D (block x 0 n) ∂μ := by
  let f := fun (j : ℕ) (x : Signs) => penalty A D (block x (↑(n*j : ℕ)) n)
  have hi (j) (_ : j ∈ Finset.range m) : Integrable (f j) μ :=
    integrable_block μ (penalty A D) _ _
  have hm := integral_mono (integrable_block μ (fun w => Real.log ‖wordProd A w‖) 0 (n*m))
    ((integrable_const (Real.log D)).add (integrable_finsetSum _ hi))
    (fun x => penalty_bound A hd hb hne x n m)
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_finsetSum _ hi] at hm
  simp only [f,integral_block μ h] at hm
  simpa [mean] using hm

theorem ae_extremal [Nonempty ι] (h : MeasurePreserving shiftOne μ μ) {D : ℝ} (hd : 1 ≤ D)
    (hb : ProductBound A D) (hne : ∀ w, wordProd A w ≠ 0)
    (hz : ∀ n, 0 < n → 0 ≤ mean A μ n) : ∀ᵐ x ∂μ, Repeats x ∧ Extremal A x := by
  have hD : 0 < D := zero_lt_one.trans_le hd
  have lower (n : ℕ) : ∀ᵐ x ∂μ, 1/D ≤ ‖wordProd A (block x 0 n)‖ := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Eventually.of_forall fun x => by simpa [block,wordProd] using (one_div_le_one_div_of_le zero_lt_one hd)
    let p := fun x : Signs => penalty A D (block x 0 n)
    have hp : (∫ x, p x ∂μ) = 0 := by
      refine le_antisymm (integral_nonpos (fun x => min_le_left _ _)) ?_
      by_contra! hneg
      obtain ⟨m,hm⟩ := exists_nat_gt (Real.log D / -(∫ x, p x ∂μ))
      have hm' : 0 < m := by
        exact_mod_cast (div_nonneg (Real.log_nonneg hd) (neg_pos.mpr hneg).le).trans_lt hm
      have he := (hz (n*m) (Nat.mul_pos hn hm')).trans (mean_penalty A μ h hd hb hne n m)
      change 0 ≤ Real.log D + m * ∫ x, p x ∂μ at he
      linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hm]
    have hi : Integrable p μ := integrable_block μ (penalty A D) 0 n
    have ha : (fun x => -p x) =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg (fun x => neg_nonneg.mpr (min_le_left _ _)) hi.neg).mp
      change (∫ x, -p x ∂μ) = 0
      rw [integral_neg,hp,neg_zero]
    filter_upwards [ha] with x hx
    have he : p x = 0 := neg_eq_zero.mp hx
    have hlog : 0 ≤ Real.log (D * ‖wordProd A (block x 0 n)‖) := he ▸ (min_le_right _ _ : p x ≤ _)
    rw [div_le_iff₀ hD,mul_comm]
    exact (Real.log_nonneg_iff (mul_pos hD (norm_pos_iff.mpr (hne _)))).mp hlog
  have hh (n m : ℕ) : ∀ᵐ x ∂μ, 1/D ≤ ‖wordProd A (block x (↑m) n)‖ := by
    simpa only [shift_block,zero_add] using (h.iterate m).quasiMeasurePreserving.ae (lower n)
  filter_upwards [ae_repeats μ h,ae_all_iff.mpr (fun n => ae_all_iff.mpr (hh n))] with x hx hx'
  refine ⟨hx,1/D,by positivity,fun i n => ?_⟩
  obtain ⟨j,hj,he⟩ := hx i n 0
  rw [← he,← Int.toNat_of_nonneg hj]
  exact hx' n j.toNat

end StrictStability.Fold
