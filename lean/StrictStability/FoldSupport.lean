module

public import StrictStability.FoldMean
public import StrictStability.FoldClosed
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Bool → Matrix ι ι ℝ)

def ZeroExponent (μ : Measure Signs) :=
  IsGLB ((fun n : ℕ => mean A μ n / (n:ℝ)) '' Set.Ici 1) 0

/-- On the folding family the log norm is bounded independently of the block
length. Subadditivity rules out a negative mean at any single length. -/
theorem zeroExponent_of_support [Nonempty ι] (μ : Measure Signs) [IsProbabilityMeasure μ]
    (h : MeasurePreserving shiftOne μ μ) (hne : ∀ w, wordProd A w ≠ 0) {D : ℝ}
    (hb : ProductBound A D)
    (hu : ∃ c : ℝ, 0 < c ∧ ∀ x : Signs, Paperfolding x → ∀ i n, c ≤ ‖wordProd A (block x i n)‖)
    (hs : μ.support ⊆ {x | Paperfolding x}) : ZeroExponent A μ := by
  obtain ⟨c,hc,hu⟩ := hu
  have hi (n : ℕ) := integrable_block μ (fun w => Real.log ‖wordProd A w‖) 0 n
  have hlo (n : ℕ) : Real.log c ≤ mean A μ n := by
    have he := integral_mono_ae (integrable_const (Real.log c)) (hi n) (by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
      exact Real.log_le_log hc (hu x (hs hx) 0 n))
    simpa [mean] using he
  have hhi (n : ℕ) : mean A μ n ≤ Real.log D := by
    have he := integral_mono (hi n) (integrable_const (Real.log D)) (fun x =>
      Real.log_le_log (norm_pos_iff.mpr (hne _)) (hb _))
    simpa [mean] using he
  constructor
  · rintro _ ⟨n,_,rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg _)
    by_contra! hn
    obtain ⟨m,hm⟩ := exists_nat_gt (-Real.log c / -mean A μ n)
    have ht := (div_lt_iff₀ (neg_pos.mpr hn)).mp hm
    linarith [(hlo (n*m)).trans (mean_mul A μ h hne n m)]
  · intro b hb'
    by_contra! hpos
    obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (Real.log D / b))
    have hp : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
    have h₁ := (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hn)
    have h₂ : b ≤ mean A μ n / (n:ℝ) := hb' ⟨n,show 1 ≤ n by exact_mod_cast hp,rfl⟩
    linarith [(le_div_iff₀ hp).mp h₂,hhi n]

end StrictStability.Fold
