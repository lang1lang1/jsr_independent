module

public import StrictStability.FoldContractions
public import StrictStability.FoldSupport

@[expose] public section

open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace StrictStability.Fold

theorem zeroExponent_iff_support {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Bool → Matrix ι ι ℝ) (μ : Measure Signs) [IsProbabilityMeasure μ]
    (h : MeasurePreserving shiftOne μ μ) (hdet : ∀ b, 0 < (A b).det)
    (hb : ∃ D, 0 < D ∧ ProductBound A D)
    (hr : ∀ x, Repeats x ∧ Extremal A x ↔ Paperfolding x)
    (hu : ∃ c : ℝ, 0 < c ∧ ∀ x : Signs, Paperfolding x → ∀ i n, c ≤ ‖wordProd A (block x i n)‖) :
    ZeroExponent A μ ↔ μ.support ⊆ {x | Paperfolding x} := by
  obtain ⟨D,_,hb⟩ := hb
  have hne := word_ne_zero_of_det A hdet
  refine ⟨fun hz => ?_,zeroExponent_of_support A μ h hne hb hu⟩
  have hd : 1 ≤ D := by simpa [wordProd] using hb []
  have hn (n : ℕ) (hn : 0 < n) : 0 ≤ mean A μ n := by
    have h₀ : 0 ≤ mean A μ n / n := hz.1 ⟨n,hn,rfl⟩
    simpa using (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp h₀
  apply Measure.support_subset_of_isClosed isClosed_paperfolding
  exact (ae_extremal A μ h hd hb hne hn).mono fun x hx => (hr x).mp hx

/-- The invariant probabilities of exponent zero for either representation. -/
theorem zeroExponent_pairs (k : ℕ) (hk : 100 ≤ k) (μ : Measure Signs) [IsProbabilityMeasure μ]
    (h : MeasurePreserving shiftOne μ μ) :
    (ZeroExponent (Signed.realPair (Signed.parameter k)) μ ↔ μ.support ⊆ {x | Paperfolding x}) ∧
    (ZeroExponent (Positive.pair (1/2^k)) μ ↔ μ.support ⊆ {x | Paperfolding x}) := by
  obtain ⟨hs,hp⟩ := paperfolding_pairs k hk
  refine ⟨zeroExponent_iff_support _ μ h ?_ hs.bounded hs.recurrent hs.uniform,
    zeroExponent_iff_support _ μ h (fun b => (hp.determinant b).2) hp.bounded hp.characterization hp.uniform⟩
  intro b
  rw [Signed.realPair,← RingHom.map_det]
  exact Rat.cast_pos.mpr (hs.determinant b)

end StrictStability.Fold
