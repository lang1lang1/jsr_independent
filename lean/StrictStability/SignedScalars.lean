module

public import StrictStability.Symmetric
public import StrictStability.CompanionDet
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! Restriction of scalars from the third cyclotomic field. -/

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Signed

def ω : ℂ := (-1 + Real.sqrt 3 * Complex.I)/2

theorem root : ω^2 + ω + 1 = 0 := by
  have h : ((Real.sqrt 3 : ℂ) * Complex.I)^2 = -3 := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.I_sq]; norm_num
  unfold ω; linear_combination h / 4

theorem conj_ne : conj ω ≠ ω := by
  intro h
  have he := congrArg Complex.im h
  simp [ω, map_ofNat] at he
  linarith [Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)]

def cyclo : Subring ℂ where
  carrier := {z | ∃ a b : ℚ, z = a + b*ω}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast;ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast;ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d,a*d+b*c-b*d,?_⟩
    push_cast
    linear_combination b*d*root

theorem rat_mem (a : ℚ) : (a : ℂ) ∈ cyclo := ⟨a,0,by simp⟩
theorem omega_mem : ω ∈ cyclo := ⟨0,1,by simp⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def transform : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks 1 (ω • (1 : Matrix ι ι ℂ)) 1 (conj ω • (1 : Matrix ι ι ℂ))

theorem det_transform : (transform (ι := ι)).det ≠ 0 := by
  rw [transform, det_fromBlocks_one₁₁, one_mul, ← sub_smul, det_smul, det_one, mul_one]
  exact pow_ne_zero _ (sub_ne_zero.mpr conj_ne)

def splitRep (M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks M 0 0 (M.map (conj : ℂ → ℂ))

theorem split_one : splitRep (1 : Matrix ι ι ℂ) = 1 := by
  rw [splitRep, ← RingHom.mapMatrix_apply, map_one, fromBlocks_one]

omit [DecidableEq ι] in
theorem split_mul (M N : Matrix ι ι ℂ) : splitRep (M*N) = splitRep M * splitRep N := by
  unfold splitRep
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj, true_and]
  ext; simp [Matrix.mul_apply]

def expand (A B : Matrix ι ι ℚ) := fromBlocks A (-B) B (A-B)

theorem intertwine {M : Matrix ι ι ℂ} {A B : Matrix ι ι ℚ}
    (h : ∀ i j, M i j = A i j + B i j * ω) :
    transform * (Rat.castHom ℂ).mapMatrix (expand A B) = splitRep M * transform := by
  have hc : (conj ω)^2 + conj ω + 1 = 0 := by simpa using congrArg (conj : ℂ → ℂ) root
  rw [transform, expand, RingHom.mapMatrix_apply, fromBlocks_map, splitRep,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add, smul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp [h, smul_eq_mul]
  all_goals first | ring1 | linear_combination -(B i j)*root | linear_combination -(B i j)*hc

theorem det_of_intertwine {M : Matrix ι ι ℂ} {R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ}
    (h : transform * (Rat.castHom ℂ).mapMatrix R = splitRep M * transform) :
    (R.det : ℂ) = M.det * conj M.det := by
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, mul_comm, ← RingHom.map_det, splitRep, det_fromBlocks_zero₂₁,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hd
  exact mul_right_cancel₀ det_transform hd

end StrictStability.Fold.Signed

