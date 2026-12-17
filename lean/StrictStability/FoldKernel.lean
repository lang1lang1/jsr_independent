module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Squaring identities for the rational functions in the paperfolding construction. -/

noncomputable section
namespace StrictStability.Fold

variable {R : Type*} [CommRing R]

def A (z : R) := 1 + z
def W (w z : R) := 1 + w * z

def H11 (a z : R) :=
  1 - a*z + (-2-a)*z^2 + (-2+a)*z^3 + (2+2*a)*z^4 + 4*z^5 - 2*a*z^6 +
    (-3-a)*z^7 + (-1+a)*z^8 + (1+a)*z^9 + z^10

def signedNum (w s z : R) := W w z ^ 2 * A (s^2*z) ^ 7 * W w (s^2*z)
def signedDen (w z : R) := A z * W w (z^3) ^ 3
def positiveNum (s z : R) := (1-z+z^2) * A (s^2*z) ^ 5

theorem A_square (z : R) : A z * A (-z) = A (-(z^2)) := by unfold A; ring

theorem W_square {w : R} (hw : w^2+w+1 = 0) (z : R) :
    W w z * W w (-z) = W (-1-w) (-(z^2)) := by
  unfold W
  linear_combination -z^2 * hw

set_option maxHeartbeats 1200000 in
theorem H11_square {a : R} (ha : a^2+a+3 = 0) (z : R) :
    H11 a z * H11 a (-z) = H11 (-1-a) (-(z^2)) := by
  unfold H11
  linear_combination (-z^18 + 3*z^16 - 5*z^14 + 6*z^12 - 6*z^10 + 6*z^8 -
    5*z^6 + 3*z^4 - z^2) * ha

theorem signedNum_square {w : R} (hw : w^2+w+1 = 0) (s z : R) :
    signedNum w s z * signedNum w s (-z) = signedNum (-1-w) (s^2) (-(z^2)) := by
  unfold signedNum
  rw [mul_neg, show (s^2)^2 * -(z^2) = -((s^2*z)^2) by ring,
    ← W_square hw, ← W_square hw, ← A_square, mul_pow, mul_pow]
  ring

theorem signedDen_square {w : R} (hw : w^2+w+1 = 0) (z : R) :
    signedDen w z * signedDen w (-z) = signedDen (-1-w) (-(z^2)) := by
  unfold signedDen
  rw [show (-z)^3 = -(z^3) by ring, show (-(z^2))^3 = -((z^3)^2) by ring,
    ← W_square hw, ← A_square, mul_pow]
  ring

theorem positiveNum_square (s z : R) :
    positiveNum s z * positiveNum s (-z) = positiveNum (s^2) (-(z^2)) := by
  unfold positiveNum
  rw [mul_neg, show (s^2)^2 * -(z^2) = -((s^2*z)^2) by ring, ← A_square, mul_pow]
  ring

end StrictStability.Fold
