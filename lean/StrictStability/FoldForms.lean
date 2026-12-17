module

public import StrictStability.FoldDecimation

@[expose] public section

/-! The three scalar kernels, with coefficient conjugation on the quadratic generators. -/

noncomputable section
namespace StrictStability.Fold
open PowerSeries
variable {K : Type*} [Field K]

inductive Form (K : Type*) [Field K] where
  | basic
  | signed (w : K) (hw : w^2 + w + 1 = 0)
  | positive (a : K) (ha : a^2 + a + 3 = 0)

namespace Form

def bar : Form K → Form K
  | .basic => .basic
  | .signed w hw => .signed (-1-w) (by linear_combination hw)
  | .positive a ha => .positive (-1-a) (by linear_combination ha)

@[simp] theorem bar_bar (f : Form K) : f.bar.bar = f := by
  cases f <;> simp [bar]

def num (f : Form K) (s z : PowerSeries K) :=
  match f with
  | .basic => A z
  | .signed w _ => signedNum (C w) s z
  | .positive _ _ => positiveNum s z

def den (f : Form K) (z : PowerSeries K) :=
  match f with
  | .basic => 1
  | .signed w _ => signedDen (C w) z
  | .positive a _ => H11 (C a) z

theorem num_square (f : Form K) (s z : PowerSeries K) :
    f.num s z * f.num s (-z) = f.bar.num (s^2) (-(z^2)) := by
  cases f with
  | basic => exact A_square z
  | signed w hw =>
    have h : (C w)^2 + C w + 1 = 0 := by simpa using congrArg C hw
    simpa only [bar, num, map_sub, map_neg, map_one] using signedNum_square h s z
  | positive a ha => exact positiveNum_square s z

theorem den_square (f : Form K) (z : PowerSeries K) :
    f.den z * f.den (-z) = f.bar.den (-(z^2)) := by
  cases f with
  | basic => exact one_mul _
  | signed w hw =>
    have h : (C w)^2 + C w + 1 = 0 := by simpa using congrArg C hw
    simpa only [bar, den, map_sub, map_neg, map_one] using signedDen_square h z
  | positive a ha =>
    have h : (C a)^2 + C a + 3 = 0 := by simpa [map_ofNat] using congrArg C ha
    simpa only [bar, den, map_sub, map_neg, map_one] using H11_square h z

theorem map_num (f : Form K) (φ : PowerSeries K →+* PowerSeries K)
    (hφ : ∀ k : K, φ (C k) = C k) (s z : PowerSeries K) :
    φ (f.num s z) = f.num (φ s) (φ z) := by
  cases f <;> simp [num, signedNum, positiveNum, W, A, hφ]

theorem map_den (f : Form K) (φ : PowerSeries K →+* PowerSeries K)
    (hφ : ∀ k : K, φ (C k) = C k) (z : PowerSeries K) :
    φ (f.den z) = f.den (φ z) := by
  cases f <;> simp [den, signedDen, H11, W, A, hφ, map_ofNat]

theorem twist_C (k : K) : twist (C k) = C k := by
  ext n
  rw [twist, coeff_rescale, coeff_C]
  split <;> simp_all

def kernel (f : Form K) (s : K) := f.num (C s) (C s * X) * (f.den (C s * X))⁻¹

theorem den_constant (f : Form K) (s : K) : constantCoeff (f.den (C s * X)) = 1 := by
  cases f <;> simp [den, signedDen, H11, A, W]

@[simp] theorem kernel_constant (f : Form K) (s : K) : constantCoeff (f.kernel s) = 1 := by
  rw [kernel, map_mul, constantCoeff_inv, den_constant]
  cases f <;> simp [num, signedNum, positiveNum, A, W]

theorem kernel_mul (f : Form K) (s : K) :
    f.den (C s * X) * f.kernel s = f.num (C s) (C s * X) := by
  rw [kernel, mul_left_comm, PowerSeries.mul_inv_cancel _ (by rw [den_constant]; exact one_ne_zero),
    mul_one]

theorem twist_mul (f : Form K) (s : K) :
    f.den (-(C s * X)) * twist (f.kernel s) = f.num (C s) (-(C s * X)) := by
  have h := congrArg (rescale (-1 : K)) (f.kernel_mul s)
  rw [map_mul, map_den _ _ twist_C, map_num _ _ twist_C, map_mul, rescale_neg_one_X,
    show rescale (-1 : K) (C s) = C s from twist_C s, mul_neg] at h
  exact h

theorem double_twist_mul (f : Form K) (s : K) :
    f.den (-((C s * X)^2)) * double (twist (f.kernel (s^2))) =
      f.num ((C s)^2) (-((C s * X)^2)) := by
  let φ : PowerSeries K →+* PowerSeries K := (expand 2 (by decide)).toRingHom
  have hφ : ∀ k : K, φ (C k) = C k := fun _ => expand_C _ _ _
  have hX : φ X = X^2 := expand_X _ _
  have h := congrArg φ (f.twist_mul (s^2))
  rw [map_mul, map_den _ _ hφ, map_num _ _ hφ, map_neg, map_mul, hφ, hX, map_pow, ← mul_pow] at h
  exact h

theorem kernel_square (f : Form K) (s : K) :
    twist (f.kernel s) * f.kernel s = double (twist (f.bar.kernel (s^2))) := by
  have hunit : IsUnit (f.bar.den (-((C s * X)^2))) := by
    rw [isUnit_iff_constantCoeff, ← f.den_square, map_mul, den_constant, one_mul,
      ← neg_mul, ← map_neg, den_constant]
    exact isUnit_one
  apply hunit.mul_left_cancel
  rw [double_twist_mul, ← f.den_square, ← f.num_square, mul_comm (twist (f.kernel s)),
    mul_mul_mul_comm, kernel_mul, twist_mul]

/-- On alternating odd positions the entry at `2*m+1` is the conjugate coarse entry. -/
theorem decimate (f : Form K) (s : K) {x y : ℕ → K} {e : K} (he : e^2 = 1)
    (hx : ∀ i, x (2*i+1) = e * (-1)^i) (hy : ∀ i, x (2*i) = y i) (m : ℕ) :
    entry (f.kernel s) x (2*m+1) = entry (f.bar.kernel (s^2)) y m :=
  decimation (kernel_constant ..) (kernel_constant ..) (kernel_square ..) he hx hy m

end Form
end StrictStability.Fold

