module

public import StrictStability.FoldHierarchy

@[expose] public section

/-! Integer potentials for the fourth-order window inequality. -/

namespace StrictStability.Fold.Loss

def bit (a : Bool) : ℤ := if a then 1 else 0

def pairCount (a b c d e f : Bool) : ℤ :=
  bit a * bit b + bit b * bit c + bit c * bit d + bit d * bit e + bit e * bit f

def bad (a b c d e f : Bool) : ℤ :=
  let u := bit a + bit c + bit e
  let v := bit b + bit d + bit f
  if (u = 0 ∧ 0 < v ∧ v < 3) ∨ (v = 0 ∧ 0 < u ∧ u < 3) then 0 else 1

/-- `pos` distinguishes the positive representation from the signed representation. -/
def fourth (pos a b c d e f : Bool) : ℤ :=
  if pos then
    2 - 6*bit a + 4*bit b - 14*bit c + 10*bit d + 68*bit e - 74*bit f +
      (12*bit a - 8*bit b + 28*bit c)*(bit e + bit f) - 20*bit d*bit f
  else
    6 - 12*bit a + 6*bit b - 30*bit c + 18*bit d + 130*bit e - 148*bit f +
      (24*bit a - 12*bit b + 60*bit c)*(bit e + bit f) - 36*bit d*bit f

/-- A potential on the five equality indicators of a seven-sign vertex. -/
def potential (pos a b c d e : Bool) : ℤ :=
  match a, b, c, d, e with
  | false, false, false, false, false => if pos then -16 else -30
  | false, false, false, false, true  => if pos then -88 else -172
  | false, false, false, true, false  => if pos then -18 else -36
  | false, false, true, false, false  => if pos then -6 else -12
  | false, false, true, false, true   => if pos then -100 else -196
  | false, true, false, false, false  => if pos then -18 else -36
  | false, true, false, false, true   => if pos then -66 else -126
  | false, true, false, true, false   => if pos then -16 else -30
  | true, false, false, false, false  => if pos then -12 else -24
  | true, false, false, false, true   => if pos then -94 else -184
  | true, false, false, true, false   => if pos then -2 else 0
  | true, false, true, false, true    => if pos then -104 else -198
  | _, _, _, _, _ => 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem certificate : ∀ pos a b c d e f : Bool,
    let δ := potential pos b c d e f - potential pos a b c d e
    let q := fourth pos a b c d e f
    let l := bad a b c d e f
    let m := pairCount a b c d e f
    (m = 0 → δ + 2*l ≤ q) ∧ (l = 0 → m = 0 ∧ q = δ) ∧
    (m ≠ 0 → 1 ≤ m ∧ δ ≤ 198 ∧ l ≤ 1) := by decide +kernel

theorem fourth_bound (pos a b c d e f : Bool) (q : ℤ)
    (hq : pairCount a b c d e f = 0 → q = fourth pos a b c d e f)
    (hmin : -(2*256^4) ≤ q) :
    potential pos b c d e f - potential pos a b c d e + 2 * bad a b c d e f -
      2^34 * pairCount a b c d e f ≤ q := by
  have h := certificate pos a b c d e f
  by_cases hm : pairCount a b c d e f = 0
  · rw [hm, mul_zero, sub_zero, hq hm]
    exact h.1 hm
  · obtain ⟨h₁, h₂, h₃⟩ := h.2.2 hm
    omega

def cubicPotential (pos x y d : Bool) : ℤ :=
  (if pos then 34 else 42) * (if x == y then 1 else -1) * bit d

def cubic (pos x y a b : Bool) : ℤ :=
  (if pos then 34 else 42) * (if x == y then 1 else -1) * (bit a + bit b)

theorem cubic_certificate : ∀ pos x y z a : Bool,
    let b := x == z
    let δ := cubicPotential pos y z b - cubicPotential pos x y a
    (bit a * bit b = 0 → cubic pos y z a b = δ) ∧ δ ≤ 84 := by decide +kernel

theorem cubic_bound (pos a b c d e x y z : Bool) (q : ℤ)
    (hq : pairCount a b c d e (x == z) = 0 → q = cubic pos y z e (x == z))
    (hmin : -(2*256^3) ≤ q) :
    cubicPotential pos y z (x == z) - cubicPotential pos x y e -
      2^26 * pairCount a b c d e (x == z) ≤ q := by
  have h := cubic_certificate pos x y z e
  by_cases hm : pairCount a b c d e (x == z) = 0
  · have hlast : ∀ a b c d e f : Bool,
        pairCount a b c d e f = 0 → bit e * bit f = 0 := by decide +kernel
    rw [hm, mul_zero, sub_zero, hq hm, h.1 (hlast _ _ _ _ _ _ hm)]
  · have hh := (certificate pos a b c d e (x == z)).2.2 hm
    have hd := h.2
    omega

end StrictStability.Fold.Loss
