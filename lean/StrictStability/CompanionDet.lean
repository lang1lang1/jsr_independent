module

public import StrictStability.FoldRealization
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! Expanding the companion determinant along its last row. -/

open Matrix Polynomial
noncomputable section
namespace StrictStability.Fold
variable {K : Type*} [Field K]

namespace Companion

theorem det_step {n : ℕ} (a b : Vec (n+1) K) (r t : K) :
    (step a b r t).det = (-1)^n * (b (Fin.last n) - t*r*a (Fin.last n)) * (t*r)^n := by
  have he : (step a b r t).submatrix Fin.castSucc Fin.succ = diagonal (fun _ : Fin n => t*r) := by
    ext i j
    have hi : i.val+1 < n+1 := by omega
    have hj : (⟨i.val+1,hi⟩ : Fin (n+1)) = i.succ := rfl
    simp [step, Fin.succ_ne_zero, hj, diagonal_apply, eq_comm]
  rw [det_succ_row _ (Fin.last n), Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Fin.succAbove_last, Fin.succAbove_zero, he, det_diagonal]
    simp [step]
  · intro j _ hj
    simp [step, hj]

end Companion

namespace Form

theorem det_T (f : Form K) (r t : K) : (f.T r t).det = (Companion.step (f.a (r^2)) f.b r t).det := by
  rw [T, det_mul, det_mul, mul_right_comm, ← det_mul f.Linv, Linv_L, det_one, one_mul]

theorem det_T_basic (r : K) {t : K} (ht : t^2 = 1) : ((basic : Form K).T r t).det = r^2 := by
  rw [det_T]
  refine (Companion.det_step (n := 1) (basic.a (r^2)) basic.b r t).trans ?_
  simp [a, b, P, Q, A, coeff_X_pow, coeff_one]
  linear_combination r^2 * ht

private theorem coeff_odd (f : Form K) (s : K) : (f.P s).coeff 21 = 0 := by
  have h : (f.P s : PowerSeries K) = double (f.num (PowerSeries.C s) PowerSeries.X) := by
    let φ : PowerSeries K →+* PowerSeries K := (PowerSeries.expand 2 (by decide)).toRingHom
    have hφ : ∀ k : K, φ (PowerSeries.C k) = PowerSeries.C k := fun _ => PowerSeries.expand_C _ _ _
    have hX : φ PowerSeries.X = PowerSeries.X^2 := PowerSeries.expand_X _ _
    change _ = φ _
    rw [map_num _ _ hφ, hφ, hX, ← Polynomial.eval₂_C_X_eq_coe]
    cases f <;> simp [P, num, A, W, signedNum, positiveNum, Polynomial.eval₂_pow]
  rw [← Polynomial.coeff_coe, h, double, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by decide)]

private theorem signed_top {w : K} (hw : w^2+w+1 = 0) : (signed w hw).Q.coeff 20 = 1 := by
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have he : (signed w hw).Q = (1+X^2)*(1+C (3*w)*X^6+C (3*w^2)*X^12+X^18) := by
    simp only [Q, signedDen, W, A, map_mul, map_ofNat, map_pow]
    have hw' : C w ^ 3 = 1 := by rw [← map_pow,hw3,map_one]
    linear_combination (1+X^2)*X^18*hw'
  rw [he, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_one]
  norm_num

private theorem positive_top {a : K} (ha : a^2+a+3 = 0) : (positive a ha).Q.coeff 20 = 1 := by
  simp only [Q, H11, ← pow_mul, coeff_add, coeff_sub, coeff_mul_X_pow']
  norm_num [coeff_X_pow, coeff_one]

theorem det_T_signed {w : K} (hw : w^2+w+1 = 0) (r : K) {t : K} (ht : t^2 = 1) :
    ((signed w hw).T r t).det = r^20 := by
  rw [det_T]
  refine (Companion.det_step (n := 20) _ _ r t).trans ?_
  have ht' : t^20 = 1 := by rw [show 20 = 2*10 from rfl, pow_mul, ht, one_pow]
  simp [a, b, signed_top, coeff_odd, mul_pow, ht']
  norm_num

theorem det_T_positive {u : K} (ha : u^2+u+3 = 0) (r : K) {t : K} (ht : t^2 = 1) :
    ((positive u ha).T r t).det = r^20 := by
  rw [det_T]
  refine (Companion.det_step (n := 20) _ _ r t).trans ?_
  have ht' : t^20 = 1 := by rw [show 20 = 2*10 from rfl, pow_mul, ht, one_pow]
  simp [a, b, positive_top, coeff_odd, mul_pow, ht']
  norm_num

end Form
end StrictStability.Fold


