module

public import StrictStability.Limit
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Joint spectral radius of a finite nonempty family in the Euclidean operator norm. -/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section
namespace StrictStability

variable {α β ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A word is in order of application. The empty word acts as the identity. -/
def wordProd (A : α → Matrix ι ι ℝ) (w : List α) := (w.map A).reverse.prod

@[simp] theorem wordProd_nil (A : α → Matrix ι ι ℝ) : wordProd A [] = 1 := rfl

theorem wordProd_append (A : α → Matrix ι ι ℝ) (u v : List α) :
    wordProd A (u ++ v) = wordProd A v * wordProd A u := by
  simp [wordProd]

theorem wordProd_opNorm (A : α → Matrix ι ι ℝ) (w : List α) :
    ‖wordProd A w‖ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (wordProd A w)‖ := Matrix.cstar_norm_def _

variable [Fintype α] [Nonempty α] (A : α → Matrix ι ι ℝ)

/-- The largest norm among products of exactly n generators. -/
def maxNorm (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : Fin n → α => ‖wordProd A (List.ofFn w)‖

theorem maxNorm_attained (n : ℕ) :
    ∃ w : List α, w.length = n ∧ maxNorm A n = ‖wordProd A w‖ := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w : Fin n → α => ‖wordProd A (List.ofFn w)‖)
  exact ⟨List.ofFn w, List.length_ofFn, hw⟩

theorem le_maxNorm (w : List α) : ‖wordProd A w‖ ≤ maxNorm A w.length := by
  unfold maxNorm
  simpa only [List.ofFn_get] using Finset.le_sup' (fun v : Fin w.length → α => ‖wordProd A (List.ofFn v)‖)
    (Finset.mem_univ w.get)

theorem maxNorm_nonneg (n : ℕ) : 0 ≤ maxNorm A n := by
  obtain ⟨w, _, hw⟩ := maxNorm_attained A n
  rw [hw]
  exact norm_nonneg _

theorem maxNorm_submul (m n : ℕ) : maxNorm A (m+n) ≤ maxNorm A m * maxNorm A n := by
  obtain ⟨w, hw, h⟩ := maxNorm_attained A (m+n)
  rw [h, ← List.take_append_drop m w, wordProd_append, mul_comm (maxNorm A m)]
  have h₁ := le_maxNorm A (w.drop m)
  have h₂ := le_maxNorm A (w.take m)
  rw [List.length_drop, hw, Nat.add_sub_cancel_left] at h₁
  rw [List.length_take, hw, min_eq_left (Nat.le_add_right ..)] at h₂
  exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (maxNorm_nonneg A _))

/-- Joint spectral radius. The infimum formula agrees with the limit by
`tendsto_jsr`, including families whose sufficiently long products vanish. -/
def jsr : ℝ := growth (maxNorm A)

theorem tendsto_jsr :
    Tendsto (fun n : ℕ => maxNorm A n ^ (1 / (n : ℝ))) atTop (𝓝 (jsr A)) :=
  tendsto_growth (maxNorm_nonneg A) (maxNorm_submul A)

theorem jsr_nonneg : 0 ≤ jsr A := growth_nonneg (maxNorm_nonneg A)

theorem jsr_le_root {n : ℕ} (hn : 0 < n) : jsr A ≤ maxNorm A n ^ (1 / (n : ℝ)) :=
  growth_le (maxNorm_nonneg A) hn

/-- The maximum of the normalized word norms converges to the same radius. -/
theorem tendsto_max_root :
    Tendsto (fun n : ℕ => Finset.univ.sup' Finset.univ_nonempty
      (fun w : Fin n → α => ‖wordProd A (List.ofFn w)‖ ^ (1 / (n : ℝ)))) atTop (𝓝 (jsr A)) := by
  apply (tendsto_jsr A).congr
  intro n
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w : Fin n → α => ‖wordProd A (List.ofFn w)‖)
  apply le_antisymm
  · unfold maxNorm
    rw [he]
    exact Finset.le_sup' (fun w : Fin n → α => ‖wordProd A (List.ofFn w)‖ ^ (1 / (n : ℝ))) hv
  · apply Finset.sup'_le
    intro w hw
    exact Real.rpow_le_rpow (norm_nonneg _) (Finset.le_sup'
      (fun v : Fin n → α => ‖wordProd A (List.ofFn v)‖) hw) (by positivity)

variable [Fintype β] [Nonempty β] (B : β → Matrix ι ι ℝ)

theorem maxNorm_mono (h : Set.range A ⊆ Set.range B) (n : ℕ) :
    maxNorm A n ≤ maxNorm B n := by
  choose f hf using (fun i => show ∃ j, B j = A i from h ⟨i, rfl⟩)
  obtain ⟨w, hw, he⟩ := maxNorm_attained A n
  rw [he]
  simpa [wordProd, List.map_map, Function.comp_def, hf, hw] using le_maxNorm B (w.map f)

/-- Indexing by a finite alphabet or by the distinct generators gives the same value. -/
theorem jsr_range_eq (h : Set.range A = Set.range B) : jsr A = jsr B := by
  have e : maxNorm A = maxNorm B := funext fun n =>
    le_antisymm (maxNorm_mono A B h.le n) (maxNorm_mono B A h.ge n)
  rw [jsr, jsr, e]

end StrictStability
