module

public import StrictStability.Centering

@[expose] public section

/-! Matrices in the symmetric bases of binary quadratics and cubics. -/

open Matrix
noncomputable section
namespace StrictStability.Fold.Sym
variable {K : Type} [CommRing K]

def square (M : Square 2 K) : Square 3 K :=
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  !![a^2, 2*a*b, b^2; a*c, a*d+b*c, b*d; c^2, 2*c*d, d^2]

def cube (M : Square 2 K) : Square 4 K :=
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  !![a^3, 3*a^2*b, 3*a*b^2, b^3;
    a^2*c, a^2*d+2*a*b*c, 2*a*b*d+b^2*c, b^2*d;
    a*c^2, 2*a*c*d+b*c^2, a*d^2+2*b*c*d, b*d^2;
    c^3, 3*c^2*d, 3*c*d^2, d^3]

theorem square_one : square (1 : Square 2 K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [square]

theorem cube_one : cube (1 : Square 2 K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cube]

set_option maxHeartbeats 2000000 in
theorem square_mul (M N : Square 2 K) : square (M*N) = square M * square N := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [square, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 4000000 in
theorem cube_mul (M N : Square 2 K) : cube (M*N) = cube M * cube N := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cube, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem det_square (M : Square 2 K) : (square M).det = M.det^3 := by
  simp [square, det_fin_three, det_fin_two]; ring

set_option maxHeartbeats 3000000 in
theorem det_cube (M : Square 2 K) : (cube M).det = M.det^6 := by
  rw [det_succ_row_zero]
  simp [cube, Fin.sum_univ_succ, det_fin_three, det_fin_two, Fin.succAbove]; ring

theorem cube_rat {M : Square 2 ℝ} (h : RationalEntries M) : RationalEntries (cube M) := by
  choose A ha using h
  intro i j
  refine ⟨cube (Matrix.of A) i j, ?_⟩
  fin_cases i <;> fin_cases j <;> simp [cube, ha]

end StrictStability.Fold.Sym
