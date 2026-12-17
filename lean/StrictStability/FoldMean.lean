module

public import StrictStability.FoldRecurrence
public import StrictStability.FoldPotential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold

theorem integrable_block (μ : Measure Signs) [IsProbabilityMeasure μ] (g : List Bool → ℝ)
    (i : ℤ) (n : ℕ) : Integrable (fun x : Signs => g (block x i n)) μ := by
  let f : (Fin n → Bool) → ℝ := fun w => g (List.ofFn w)
  let p : Signs → (Fin n → Bool) := fun x k => x (i+k.val)
  have hp : Measurable p := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun w => ‖f w‖)).bddAbove
  exact (integrable_const C).mono' ((measurable_of_countable f).comp hp).aestronglyMeasurable
    (Eventually.of_forall fun x => hC (Set.mem_range_self (p x)))

theorem integral_block (μ : Measure Signs) [IsProbabilityMeasure μ]
    (h : MeasurePreserving shiftOne μ μ) (g : List Bool → ℝ) (m n : ℕ) :
    (∫ x, g (block x (↑m) n) ∂μ) = ∫ x, g (block x 0 n) ∂μ := by
  have hm := h.iterate m
  have he := integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (fun x : Signs => g (block x 0 n)) (Measure.map (shiftOne^[m]) μ) by
      rw [hm.map_eq]; exact (integrable_block μ g 0 n).aestronglyMeasurable)
  simpa only [hm.map_eq,shift_block,zero_add] using he.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Bool → Matrix ι ι ℝ)

def mean (μ : Measure Signs) (n : ℕ) : ℝ := ∫ x, Real.log ‖wordProd A (block x 0 n)‖ ∂μ

theorem mean_mul [Nonempty ι] (μ : Measure Signs) [IsProbabilityMeasure μ]
    (h : MeasurePreserving shiftOne μ μ) (hne : ∀ w, wordProd A w ≠ 0) (n m : ℕ) :
    mean A μ (n*m) ≤ (m:ℝ) * mean A μ n := by
  let g := fun w => Real.log ‖wordProd A w‖
  have hp (w) : 0 < ‖wordProd A w‖ := norm_pos_iff.mpr (hne w)
  induction m with
  | zero => simp [mean,block,wordProd]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.cast_succ,add_mul,one_mul]
    have h₁ := integrable_block μ g 0 (n*m)
    have h₂ := integrable_block μ g (n*m : ℕ) n
    refine le_trans (integral_mono (integrable_block μ g 0 (n*m+n)) (h₁.add h₂) ?_) ?_
    · intro x
      simp only [Pi.add_apply,g,block_add,zero_add,wordProd_append]
      refine (Real.log_le_log (norm_pos_iff.mpr ?_) (norm_mul_le _ _)).trans ?_
      · rw [← wordProd_append]; exact hne _
      · rw [Real.log_mul (hp _).ne' (hp _).ne',add_comm]
    · simp only [Pi.add_apply]
      rw [integral_add h₁ h₂,integral_block μ h g]
      exact add_le_add_left ih _

end StrictStability.Fold

