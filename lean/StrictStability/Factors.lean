module

public import StrictStability.Clock

@[expose] public section

/-! The two nonnegative affine clock factors, in the basis of Section 5. -/

open Matrix
noncomputable section
namespace StrictStability.Clock

def S : Mat :=
  !![1, 0, 0, -1, -1;
     0, 1, 0,  0,  0;
     0, 0, 1,  0,  0;
     0, 0, 0,  1,  0;
     0, 0, 0,  0,  1]

def T : Mat :=
  !![1, 0, 0, 1, 1;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

def K (t : ℝ) : Mat :=
  !![1-t, 0, 0, 2/3-t, (1-2*t)/3;
     0, 1, t, 0, 0;
     0, 0, 1-t, 0, 0;
     0, 0, 0, 1/3, 1/3;
     0, 0, 0, 0, (1-t)/3]

def L (t : ℝ) : Mat :=
  !![1+t, 0, 0, 1/4+t, (1+t)/4;
     0, 1/2, 0, 0, 0;
     0, 0, (1+t)/2, 0, 0;
     0, 0, 0, 3/4, 0;
     0, 0, 0, 0, 3*(1+t)/4]

def U : Mat := vecMulVec ![0, 0, 1, 0, 1] ![1, 2, 0, 0, 1]

def H (mark : Bool) (t : ℝ) : Mat := if mark then U * L t else L t

def edge (mark : Bool) (t : ℝ) : Mat := if mark then P * M t else M t

set_option maxHeartbeats 1500000 in
theorem change_basis : T * S = 1 ∧ S * T = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [S, T, mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

set_option maxHeartbeats 1500000 in
theorem mark_change : U * S = S * P := by
  rw [U, P, vecMulVec_mul, mul_vecMulVec]
  congr 1
  · funext i
    fin_cases i <;> norm_num [S, u, mulVec, dotProduct, Fin.sum_univ_succ]
  · funext i
    fin_cases i <;> norm_num [S, ell, vecMul, dotProduct, Fin.sum_univ_succ]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem ordinary_change (t : ℝ) : L t * K t * S = S * M t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M, b, S, L, K, mul_apply, Fin.sum_univ_succ] <;> ring

theorem factorization (mark : Bool) (t : ℝ) : H mark t * K t = S * edge mark t * T := by
  have h : H mark t * K t * S = S * edge mark t := by
    cases mark with
    | false => exact ordinary_change t
    | true =>
      change U * L t * K t * S = S * (P * M t)
      rw [mul_assoc U, mul_assoc U, ordinary_change, ← mul_assoc, mark_change, mul_assoc]
  rw [← h, mul_assoc, change_basis.2, mul_one]

set_option maxHeartbeats 1600000 in
theorem nonnegative {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (mark : Bool) :
    (∀ i j, 0 ≤ K t i j) ∧ (∀ i j, 0 ≤ H mark t i j) := by
  have hl : ∀ i j, 0 ≤ L t i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L] <;> linarith
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [K] <;> linarith
  · cases mark with
    | false => exact hl
    | true =>
      intro i j
      apply Finset.sum_nonneg (s := Finset.univ) (f := fun k => U i k * L t k j)
      intro k _
      refine mul_nonneg ?_ (hl k j)
      fin_cases i <;> fin_cases k <;> norm_num [U, vecMulVec]

/-- Each clock step depends affinely on the input scalar. -/
def Affine (W : ℝ → Mat) : Prop := ∀ t, W t = W 0 + t • (W 1 - W 0)

set_option maxHeartbeats 2000000 in
theorem affine (mark : Bool) : Affine K ∧ Affine (H mark) := by
  have hl : Affine L := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L] <;> ring
  constructor
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [K] <;> ring
  · cases mark with
    | false => exact hl
    | true =>
      intro t
      change U * L t = U * L 0 + t • (U * L 1 - U * L 0)
      rw [hl t, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub]

end StrictStability.Clock
