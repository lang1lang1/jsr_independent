module

public import StrictStability.MarkedBounds

@[expose] public section

/-! Finite reindexing and rational serialization of the binary return construction. -/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem word_submatrix (A : α → Matrix ι ι ℝ) (e : κ ≃ ι) (w : List α) :
    wordProd (fun i => (A i).submatrix e e) w = (wordProd A w).submatrix e e := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change wordProd _ ([a] ++ w) = (wordProd A ([a] ++ w)).submatrix e e
    rw [wordProd_append, wordProd_append, ih]
    simp [wordProd, submatrix_mul_equiv]

theorem submatrix_bound (A : Matrix ι ι ℝ) (e : κ ≃ ι) :
    ‖A.submatrix e e‖ ≤ Fintype.card κ * ‖A‖ :=
  opNorm_le_card _ (norm_nonneg _) fun i j => entry_norm_le A (e i) (e j)

theorem reindex_critical [Fintype α] [Nonempty α] (A : α → Matrix ι ι ℝ) (e : κ ≃ ι)
    {D : ℝ} (hd : 0 < D) (hb : ProductBound A D) :
    let r := jsr (fun i => (A i).submatrix e e)
    r ≤ 1 ∧ (r = 1 ↔ jsr A = 1) := by
  let B := fun i => (A i).submatrix e e
  have h₁ (w : List α) : ‖wordProd B w‖ ≤ Fintype.card κ * ‖wordProd A w‖ := by
    rw [show wordProd B w = _ from word_submatrix A e w]
    exact submatrix_bound _ _
  have h₂ (w : List α) : ‖wordProd A w‖ ≤ Fintype.card ι * ‖wordProd B w‖ := by
    have he : (wordProd B w).submatrix e.symm e.symm = wordProd A w := by
      rw [show wordProd B w = _ from word_submatrix A e w]
      ext i j
      simp
    exact he ▸ submatrix_bound (wordProd B w) e.symm
  have hm : jsr B ≤ 1 := jsr_le_one_of_bounded _ (D := Fintype.card κ * D + 1) (by positivity)
    fun w => (h₁ w).trans ((mul_le_mul_of_nonneg_left (hb w) (by positivity)).trans
      (le_add_of_nonneg_right zero_le_one))
  exact ⟨hm, fun h => le_antisymm (jsr_le_one_of_bounded _ hd hb) (le_of_not_gt fun h' =>
    (stable_of_dominated _ _ (by positivity) h₁ h').ne h), fun h => le_antisymm hm
    (le_of_not_gt fun h' => (stable_of_dominated _ _ (by positivity) h₂ h').ne h)⟩

variable {k : ℕ} [NeZero k] [Nonempty ι]

namespace Marked
variable (D : Fin k → Matrix ι ι ℝ) (mark : Fin k → Bool)

abbrev Space (k : ℕ) (ι : Type*) := PairCode.State k × (ι × Fin 5)

omit [Fintype ι] [Nonempty ι] [NeZero k] in
theorem rational_pencil (hD : ∀ e, RationalEntries (D e))
    {d : ℕ} (e : Fin d ≃ Space k ι) :
    ∃ A B C : Square d ℚ, ∀ t : ℚ,
      Set.range (fun i => ((pencil ![A,B] ![0,C] t) i).map (fun q => (q : ℝ))) =
      Set.range (fun b => (binary D mark t b).submatrix e e) := by
  have hq0 (b) : RationalEntries (binary D mark 0 b) := by simpa using rational D mark hD 0 b
  have hq1 : RationalEntries (binary D mark 1 true) := by simpa using rational D mark hD 1 true
  choose a ha using hq0 false
  choose b hb using hq0 true
  choose c hc using hq1.sub (hq0 true)
  let A : Square d ℚ := Matrix.of fun i j => a (e i) (e j)
  let B : Square d ℚ := Matrix.of fun i j => b (e i) (e j)
  let C : Square d ℚ := Matrix.of fun i j => c (e i) (e j)
  refine ⟨A, B, C, fun t => ?_⟩
  let f := fun i => ((pencil ![A,B] ![0,C] t) i).map (fun q => (q : ℝ))
  let g := fun bit => (binary D mark t bit).submatrix e e
  have h0 : f 0 = g false := by
    have hfix : binary D mark (t : ℝ) false = binary D mark 0 false := PairCode.fixed _ _ _ _
    ext i j
    simp [f, g, pencil, A, ha, hfix]
  have h1 : f 1 = g true := by
    ext i j
    simp [f, g, pencil, B, C, hb, hc, affine D mark (t : ℝ)]
  change Set.range f = Set.range g
  ext X
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨false, h0.symm⟩
    · exact ⟨true, h1.symm⟩
  · rintro ⟨(_ | _), rfl⟩
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩

theorem realizes {S : ℕ → Prop} (hD : ∀ e, RationalEntries (D e))
    {C : ℝ} (hc : 0 < C) (hd : ProductBound D C) (hr : Reads D mark S) :
    ∃ A B C : Square (Fintype.card (Space k ι)) ℚ, Realizes A B C S := by
  let e := (Fintype.equivFin (Space k ι)).symm
  obtain ⟨A, B, F, h⟩ := rational_pencil D mark hD e
  obtain ⟨P, hp, hb⟩ := binary_bounded D mark hc hd
  refine ⟨A, B, F, fun t ht hu => ?_⟩
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hu' : (t : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hu
  have he := reindex_critical _ e (zero_lt_one.trans_le hp) (hb t ht'.le hu')
  have hh := (binary_critical D mark hc hd hr ht'.le hu').2
  dsimp only [radius]
  rw [jsr_range_eq _ _ (h t)]
  refine ⟨he.1, he.2.trans (hh.trans ?_)⟩
  rw [or_iff_right ht'.ne']
  apply exists_congr
  intro n
  have hv : ((parameter n : ℚ) : ℝ) = (1/2 : ℝ)^(4^n : ℕ) := by simp [parameter]
  rw [← hv, Rat.cast_inj]

end Marked

/-- The reader matrices before adding the scalar clock and the return code. -/
def MatrixReader (S : ℕ → Prop) : Prop :=
  ∃ (k d : ℕ) (_ : NeZero k) (_ : NeZero d) (D : Fin k → Square d ℝ) (mark : Fin k → Bool),
    (∀ e, RationalEntries (D e)) ∧ (∃ C : ℝ, 0 < C ∧ ProductBound D C) ∧ Reads D mark S

theorem construction_of_readers (h : ∀ S : ℕ → Prop, (REPred fun n => ¬ S n) → MatrixReader S) :
    Construction := by
  intro S hs
  obtain ⟨k, d, hk, hd, D, m, hq, ⟨C, hc, hb⟩, hr⟩ := h S hs
  exact ⟨_, ⟨Fintype.card_pos.ne'⟩, Marked.realizes D m hq hc hb hr⟩

theorem negative_of_readers (h : ∀ S : ℕ → Prop, (REPred fun n => ¬ S n) → MatrixReader S) :
    ¬ OP00162 := negative_of_construction (construction_of_readers h)

end StrictStability
