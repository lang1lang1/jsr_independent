module

public import StrictStability.FoldMatrix
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-! Polynomial companion coefficients in orders two and twenty-one. -/

noncomputable section
namespace StrictStability.Fold
open PowerSeries Companion Matrix
variable {K : Type*} [Field K]

namespace Form

abbrev dim : Form K → ℕ
  | .basic => 2
  | .signed .. | .positive .. => 21

instance (f : Form K) : NeZero f.dim := ⟨by cases f <;> simp [dim]⟩

def P (f : Form K) (s : K) : Polynomial K :=
  match f with
  | .basic => A (Polynomial.X^2)
  | .signed w _ => signedNum (Polynomial.C w) (Polynomial.C s) (Polynomial.X^2)
  | .positive _ _ => positiveNum (Polynomial.C s) (Polynomial.X^2)

def Q (f : Form K) : Polynomial K :=
  match f with
  | .basic => 1
  | .signed w _ => signedDen (Polynomial.C w) (Polynomial.X^2)
  | .positive a _ => H11 (Polynomial.C a) (Polynomial.X^2)

theorem deg_P (f : Form K) (s : K) : (f.P s).natDegree ≤ f.dim := by
  cases f <;> simp only [P, dim, signedNum, positiveNum, W, A] <;> compute_degree!

theorem deg_Q (f : Form K) : f.Q.natDegree < f.dim := by
  cases f <;> simp only [Q, dim, signedDen, H11, W, A] <;> compute_degree!

theorem P_zero (f : Form K) (s : K) : (f.P s).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  cases f <;> simp [P, A, W, signedNum, positiveNum]

theorem Q_zero (f : Form K) : f.Q.coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  cases f <;> simp [Q, A, W, signedDen, H11]

def a (f : Form K) (s : K) : Vec f.dim K := fun i => (f.P s).coeff (i.val+1)
def b (f : Form K) : Vec f.dim K := fun i => f.Q.coeff i.val

@[simp] theorem b_zero (f : Form K) : f.b 0 = 1 := f.Q_zero

theorem numerator_eval (f : Form K) (s r : K) :
    numerator (f.a s) r = (f.P s).eval₂ C (C r * X) := by
  rw [numerator, Polynomial.eval₂_eq_sum_range' C (Nat.lt_succ_of_le (f.deg_P s)),
    Finset.sum_range_succ', f.P_zero, map_one, pow_zero, one_mul, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm, atRow, dite_eq_left (Finset.mem_range.mp hi)]
  rfl

theorem denominator_eval (f : Form K) (r : K) :
    denominator f.b r = f.Q.eval₂ C (C r * X) := by
  rw [denominator, Polynomial.eval₂_eq_sum_range' C f.deg_Q]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm, atRow, dite_eq_left (Finset.mem_range.mp hi)]
  rfl

theorem numerator_eq (f : Form K) (r : K) :
    numerator (f.a (r^2)) r = double (f.num (C (r^2)) (C (r^2)*X)) := by
  rw [numerator_eval]
  let φ : PowerSeries K →+* PowerSeries K := (expand 2 (by decide)).toRingHom
  have hφ : ∀ k : K, φ (C k) = C k := fun _ => expand_C _ _ _
  have hX : φ X = X^2 := expand_X _ _
  change _ = φ _
  rw [map_num f φ hφ, map_mul φ, hφ, hX, map_pow, ← mul_pow]
  cases f <;> simp [P, num, signedNum, positiveNum, A, W, Polynomial.eval₂_pow]

theorem denominator_eq (f : Form K) (r : K) :
    denominator f.b r = double (f.den (C (r^2)*X)) := by
  rw [denominator_eval]
  let φ : PowerSeries K →+* PowerSeries K := (expand 2 (by decide)).toRingHom
  have hφ : ∀ k : K, φ (C k) = C k := fun _ => expand_C _ _ _
  have hX : φ X = X^2 := expand_X _ _
  change _ = φ _
  rw [map_den f φ hφ, map_mul φ, hφ, hX, map_pow, ← mul_pow]
  cases f <;> simp [Q, den, signedDen, H11, A, W, Polynomial.eval₂_pow]

/-- The first coordinate of the companion product started at `b` is the scalar
entry for the three kernels of the paper. -/
theorem matrix_entry (f : Form K) (r : K) {x : ℕ → K} (hx : ∀ i, x i ^ 2 = 1) (n : ℕ) :
    (product (f.a (r^2)) f.b r x n *ᵥ f.b) 0 = entry (f.kernel (r^2)) x n := by
  apply Companion.entry_eq _ _ _ hx (kernel_constant ..)
  · rw [denominator_eq, double, constantCoeff_expand, den_constant]
  · rw [denominator_eq, numerator_eq, double, double, ← map_mul, kernel_mul]





def e (f : Form K) : Vec f.dim K := Pi.single 0 1

def shear (f : Form K) : Mat f.dim K := vecMulVec (f.b - f.e) f.e
def L (f : Form K) : Mat f.dim K := 1 + f.shear
def Linv (f : Form K) : Mat f.dim K := 1 - f.shear

theorem shear_sq (f : Form K) : f.shear * f.shear = 0 := by
  rw [shear, vecMulVec_mul_vecMulVec]
  simp [e, single_dotProduct]

@[simp] theorem L_Linv (f : Form K) : f.L * f.Linv = 1 := by
  rw [L, Linv, add_mul, one_mul, mul_sub, mul_one, shear_sq, sub_zero, sub_add_cancel]

@[simp] theorem Linv_L (f : Form K) : f.Linv * f.L = 1 := by
  rw [L, Linv, sub_mul, one_mul, mul_add, mul_one, shear_sq, add_zero, add_sub_cancel_right]

@[simp] theorem L_e (f : Form K) : f.L *ᵥ f.e = f.b := by
  rw [L, add_mulVec, one_mulVec, shear, vecMulVec_mulVec]
  simp [e]

@[simp] theorem Linv_zero (f : Form K) (v : Vec f.dim K) : (f.Linv *ᵥ v) 0 = v 0 := by
  rw [Linv, sub_mulVec, one_mulVec, shear, vecMulVec_mulVec]
  simp [e]

def T (f : Form K) (r t : K) := f.Linv * step (f.a (r^2)) f.b r t * f.L

def Tprod (f : Form K) (r : K) (x : ℕ → K) (n : ℕ) :=
  ((List.range n).map (fun j => f.T r (x (j+1)))).reverse.prod

theorem Tprod_conjugate (f : Form K) (r : K) (x : ℕ → K) (n : ℕ) :
    f.Tprod r x n = f.Linv * product (f.a (r^2)) f.b r x n * f.L := by
  induction n with
  | zero => simp [Tprod, product]
  | succ n ih =>
    have hs : f.Tprod r x (n+1) = f.T r (x (n+1)) * f.Tprod r x n := by
      simp [Tprod, List.range_succ]
    rw [hs, ih, product_succ, T]
    simp only [mul_assoc]
    rw [← mul_assoc f.L f.Linv, L_Linv, one_mul]

theorem Tprod_entry (f : Form K) (r : K) {x : ℕ → K} (hx : ∀ i, x i ^ 2 = 1) (n : ℕ) :
    f.Tprod r x n 0 0 = entry (f.kernel (r^2)) x n := by
  have he : (f.Tprod r x n *ᵥ f.e) 0 = f.Tprod r x n 0 0 := by
    rw [e, mulVec_single_one]; rfl
  rw [← he, Tprod_conjugate, ← mulVec_mulVec, L_e, ← mulVec_mulVec, Linv_zero, matrix_entry _ _ hx]

theorem Tprod_decimation (f : Form K) (r : K) {x y : ℕ → K} {ε : K}
    (hε : ε^2 = 1) (hx : ∀ i, x i ^ 2 = 1) (hodd : ∀ i, x (2*i+1) = ε * (-1)^i)
    (heven : ∀ i, x (2*i) = y i) (m : ℕ) :
    f.Tprod r x (2*m+1) 0 0 = f.bar.Tprod (r^2) y m 0 0 := by
  have hy (i : ℕ) : y i ^ 2 = 1 := by rw [← heven, hx]
  rw [Tprod_entry _ _ hx, Tprod_entry _ _ hy, decimate _ _ hε hodd heven]

end Form
end StrictStability.Fold

