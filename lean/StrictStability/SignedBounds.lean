module

public import StrictStability.SignedSpectrum
public import StrictStability.FoldBounds
public import StrictStability.Weighted

@[expose] public section

/-! Norm comparison for the restriction of scalars in dimension 126. -/

open Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold.Signed

def realPair (r : ℚ) (x : Bool) : Square 126 ℝ := (Rat.castHom ℝ).mapMatrix (rational r x)

theorem real_word (r : ℚ) (w : List Bool) : wordProd (realPair r) w =
    (Rat.castHom ℝ).mapMatrix (reindex index index (w.map (pair r)).reverse.prod) := by
  rw [← rational_word, map_list_prod, List.map_reverse, List.map_map]
  rfl

private theorem square_bound {M : Square 2 ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, ‖M i j‖ ≤ b)
    (i j : Fin 3) : ‖Sym.square M i j‖ ≤ 2*b^2 := by
  have hp (i j k l : Fin 2) : ‖M i j‖*‖M k l‖ ≤ b^2 := by
    rw [sq]; exact mul_le_mul (h _ _) (h _ _) (norm_nonneg _) hb
  fin_cases i <;> fin_cases j <;> simp [Sym.square] <;> try apply (norm_add_le ..).trans
  all_goals try simp only [norm_mul]
  all_goals first
    | exact (pow_le_pow_left₀ (norm_nonneg _) (h _ _) 2).trans (by linarith [sq_nonneg b])
    | linarith only [sq_nonneg b,hp 0 0 0 1,hp 0 0 1 0,hp 0 0 1 1,hp 0 1 1 0,hp 0 1 1 1,hp 1 0 1 1]

def amplitude (r : ℂ) (x : Signs) (a : ℤ) (n : ℕ) : ℝ :=
  ‖((block x (a+1) n).map (raw r)).reverse.prod 0 0‖

theorem raw_bound {r : ℂ} (hr : ‖r‖ ≤ 1/2^100) (x : Signs) (a : ℤ) (n : ℕ) (i j : Space) :
    ‖((block x (a+1) n).map (raw r)).reverse.prod i j‖ ≤ 2*amplitude r x a n := by
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  have h := square_bound (norm_nonneg _) ((Form.basic : Form ℂ).Tprod_max hr x a n) i j
  have g := minus.Tprod_max hr x a n k l
  rw [amplitude,raw_word,kroneckerMap_apply,norm_mul]
  change _ ≤ 2 * ‖((Form.basic : Form ℂ).Tprod r (letters x a) n 0 0)^2 * minus.Tprod r (letters x a) n 0 0‖
  rw [norm_mul,norm_pow,Form.Tprod_entry _ _ (sq_letters x a), Form.Tprod_entry _ _ (sq_letters x a),← mul_assoc]
  exact mul_le_mul h g (norm_nonneg _) (by positivity)

section
variable {ι : Type} [Fintype ι]

def size (M : Matrix ι ι ℂ) := 1 + ∑ i, ∑ j, ‖M i j‖


private theorem size_pos (M : Matrix ι ι ℂ) : 0 < size M := by unfold size; positivity

private theorem transfer {A : Matrix ι ι ℂ} (U V : Matrix ι ι ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, ‖A i j‖ ≤ b) (i j : ι) : ‖(U*(A*V)) i j‖ ≤ size U * (b * size V) := by
  have hV (k : ι) : ‖(A*V) k j‖ ≤ b * size V := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ l, b * ∑ t, ‖V l t‖ := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        exact mul_le_mul (h k l) (Finset.single_le_sum (f := fun t => ‖V l t‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _) hb
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb
  rw [Matrix.mul_apply]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ l, ‖U i l‖ * (b*size V) := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hV l) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := fun k => ∑ l, ‖U k l‖)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
        (mul_nonneg hb (size_pos V).le)

end

def distortion : ℝ := size (transform (ι := Space)) * size (transform (ι := Space))⁻¹

theorem distortion_pos : 0 < distortion := mul_pos (size_pos _) (size_pos _)

private theorem cast_entry (r : ℚ) (w : List Bool) (i j : Double) :
    ‖(Rat.castHom ℂ).mapMatrix (w.map (pair r)).reverse.prod i j‖ =
    ‖wordProd (realPair r) w (index i) (index j)‖ := by
  rw [real_word,← Complex.norm_real]
  simp [RingHom.mapMatrix_apply]

theorem compare {r : ℚ} (hr : ‖(r : ℂ)‖ ≤ 1/2^100) (x : Signs) (a : ℤ) (n : ℕ) :
    amplitude r x a n ≤ distortion * ‖wordProd (realPair r) (block x (a+1) n)‖ ∧
    ‖wordProd (realPair r) (block x (a+1) n)‖ ≤ (252 * distortion) * amplitude r x a n := by
  let w := block x (a+1) n
  let M := (w.map (raw (r:ℂ))).reverse.prod
  let R := (Rat.castHom ℂ).mapMatrix (w.map (pair r)).reverse.prod
  let U := transform (ι := Space)
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr det_transform
  have he : U * R = splitRep M * U := word_spec r w
  have hp : 0 ≤ amplitude r x a n := norm_nonneg _
  constructor
  · have hv : splitRep M = U * (R * U⁻¹) := by rw [← mul_assoc,he, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    have hb (i j : Double) : ‖R i j‖ ≤ ‖wordProd (realPair r) w‖ :=
      (cast_entry r w i j).le.trans (entry_norm_le _ _ _)
    change ‖splitRep M (.inl 0) (.inl 0)‖ ≤ size U * size U⁻¹ * ‖wordProd (realPair r) w‖
    rw [hv]
    exact (transfer U U⁻¹ (norm_nonneg _) hb _ _).trans (le_of_eq (by ring))
  · have hv : R = U⁻¹ * (splitRep M * U) := by rw [← he, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    have hb (i j : Double) : ‖splitRep M i j‖ ≤ 2*amplitude r x a n := by
      cases i <;> cases j <;> simp only [splitRep, fromBlocks_apply₁₁,fromBlocks_apply₁₂,
        fromBlocks_apply₂₁,fromBlocks_apply₂₂,map_apply, RCLike.norm_conj, Matrix.zero_apply, norm_zero]
      all_goals first | exact raw_bound hr x a n _ _ | positivity
    refine (opNorm_le_card _ (mul_nonneg (size_pos U⁻¹).le
      (mul_nonneg (by positivity : 0 ≤ 2*amplitude r x a n) (size_pos U).le)) ?_).trans ?_
    · intro i j
      obtain ⟨i,rfl⟩ := index.surjective i
      obtain ⟨j,rfl⟩ := index.surjective j
      rw [← cast_entry]
      change ‖R i j‖ ≤ _
      rw [hv]
      exact transfer U⁻¹ U (by positivity) hb i j
    · rw [Fintype.card_fin]
      change _ ≤ 252 * (size U * size U⁻¹) * amplitude r x a n
      push_cast; exact le_of_eq (by ring)

end StrictStability.Fold.Signed
