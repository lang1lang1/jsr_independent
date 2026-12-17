module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! A multiplicative form of Fekete's lemma, including the zero growth case. -/

open Filter Set
open scoped Topology

noncomputable section
namespace StrictStability

/-- The infimum is taken over strictly positive lengths. -/
def growth (a : ℕ → ℝ) : ℝ :=
  sInf ((fun n : ℕ => a n ^ (1 / (n : ℝ))) '' Ici 1)

theorem growth_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) : 0 ≤ growth a := by
  apply le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _)
  rintro _ ⟨n, _, rfl⟩
  exact Real.rpow_nonneg (ha n) _

theorem growth_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {n : ℕ} (hn : 0 < n) :
    growth a ≤ a n ^ (1 / (n : ℝ)) := by
  unfold growth
  refine csInf_le ?_ ⟨n, hn, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨m, _, rfl⟩
  exact Real.rpow_nonneg (ha m) _

/-- No positivity assumption on the limit, and no lower bound on log growth. -/
theorem tendsto_growth {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hm : ∀ m n, a (m + n) ≤ a m * a n) :
    Tendsto (fun n : ℕ => a n ^ (1 / (n : ℝ))) atTop (𝓝 (growth a)) := by
  have h : Submultiplicative a := hm
  simpa only [growth, Submultiplicative.lim, one_div] using h.tendsto_lim ha

end StrictStability
