module

public import StrictStability.Weighted
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! Products and extremality on simultaneous tracks. -/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace StrictStability

variable {α β ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem block_map (x : ℤ → α) (f : α → β) (i : ℤ) (n : ℕ) :
    block (f ∘ x) i n = (block x i n).map f := by simp [block, List.map_ofFn, Function.comp_def]

theorem UniformlyRecurrent.map {x : ℤ → α} (h : UniformlyRecurrent x) (f : α → β) :
    UniformlyRecurrent (f ∘ x) := by
  intro i n
  obtain ⟨L, hL⟩ := h i n
  refine ⟨L, fun j => ?_⟩
  obtain ⟨k, hk, hk', he⟩ := hL j
  exact ⟨k, hk, hk', by rw [block_map, block_map, he]⟩

theorem word_map (A : β → Matrix ι ι ℝ) (f : α → β) (w : List α) :
    wordProd (A ∘ f) w = wordProd A (w.map f) := by simp [wordProd, List.map_map]

theorem extremal_map (A : β → Matrix ι ι ℝ) (f : α → β) (x : ℤ → α) :
    Extremal (A ∘ f) x ↔ Extremal A (f ∘ x) := by simp only [Extremal, block_map, word_map]

theorem tensor_upper (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    ‖U ⊗ₖ V‖ ≤ Fintype.card (ι × κ) * (‖U‖ * ‖V‖) := by
  apply opNorm_le_card _ (by positivity)
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [kronecker_apply, norm_mul]
  exact mul_le_mul (entry_norm_le _ _ _) (entry_norm_le _ _ _) (norm_nonneg _) (norm_nonneg _)

theorem tensor_lower (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    ‖U‖ * ‖V‖ ≤ Fintype.card (ι × κ) * ‖U ⊗ₖ V‖ := by
  have h (i j : ι) : ‖U i j‖ * ‖V‖ ≤ Fintype.card κ * ‖U ⊗ₖ V‖ := by
    rw [← norm_smul]
    apply opNorm_le_card _ (norm_nonneg _)
    exact fun k l => entry_norm_le (U ⊗ₖ V) (i,k) (j,l)
  rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_comm ‖U‖, ← Real.norm_of_nonneg (norm_nonneg V),
    ← norm_smul]
  apply opNorm_le_card _ (by positivity)
  intro i j
  rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
  exact h i j

variable (A : α → Matrix ι ι ℝ) (B : α → Matrix κ κ ℝ)

def parallel (a : α) := A a ⊗ₖ B a

theorem parallel_word (w : List α) :
    wordProd (parallel A B) w = wordProd A w ⊗ₖ wordProd B w := by
  induction w with
  | nil => exact one_kronecker_one.symm
  | cons a w ih =>
    change wordProd (parallel A B) ([a] ++ w) = wordProd A ([a] ++ w) ⊗ₖ wordProd B ([a] ++ w)
    rw [wordProd_append, wordProd_append, wordProd_append, ih, mul_kronecker_mul]
    simp [wordProd, parallel]

theorem parallel_bound {C D : ℝ} (hc : 0 ≤ C) (ha : ProductBound A C) (hb : ProductBound B D) :
    ProductBound (parallel A B) (Fintype.card (ι × κ) * (C * D)) := by
  intro w
  rw [parallel_word]
  exact (tensor_upper _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (ha w) (hb w) (norm_nonneg _) hc) (by positivity))

theorem parallel_extremal [Nonempty ι] [Nonempty κ] {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    (ha : ProductBound A C) (hb : ProductBound B D) (x : ℤ → α) :
    Extremal (parallel A B) x ↔ Extremal A x ∧ Extremal B x := by
  let d : ℝ := Fintype.card (ι × κ)
  have hdim : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rintro ⟨ε, hε, he⟩
    have hu (i : ℤ) (n : ℕ) : ε / d ≤ ‖wordProd A (block x i n)‖ * ‖wordProd B (block x i n)‖ := by
      apply (div_le_iff₀' hdim).mpr
      apply (he i n).trans
      rw [parallel_word]
      exact tensor_upper _ _
    refine ⟨⟨ε / d / D, by positivity, fun i n => (div_le_iff₀ hd).mpr ?_⟩,
      ⟨ε / d / C, by positivity, fun i n => (div_le_iff₀' hc).mpr ?_⟩⟩
    · exact (hu i n).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    · exact (hu i n).trans (mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _))
  · rintro ⟨⟨c, hc', ha'⟩, b, hb', hb''⟩
    refine ⟨c*b/d, by positivity, fun i n => (div_le_iff₀' hdim).mpr ?_⟩
    rw [parallel_word]
    exact (mul_le_mul (ha' i n) (hb'' i n) hb'.le (norm_nonneg _)).trans (tensor_lower _ _)

end StrictStability
