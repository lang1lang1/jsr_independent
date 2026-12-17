module

public import StrictStability.FoldMajor

@[expose] public section

/-! Uniform coefficient estimates for the three concrete kernels. -/

noncomputable section
namespace StrictStability.Fold.Form
open PowerSeries
variable {K : Type*} [NormedField K]

private theorem root_bound {a : K} {m : ℕ} (hm : m ≤ 3) (ha : a^2+a+m = 0) : ‖a‖ ≤ 3 := by
  have h : ‖a‖^2 ≤ ‖a‖ + 3 := by
    rw [← norm_pow, show a^2 = -(a+m) by linear_combination ha, norm_neg]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    have hb (n : ℕ) : ‖(n : K)‖ ≤ (n : ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, Nat.cast_succ]
        exact (norm_add_le ..).trans (add_le_add ih (by simp))
    exact (hb m).trans (by exact_mod_cast hm)
  nlinarith [norm_nonneg a]

private theorem omega_bound {w : K} (hw : w^2+w+1 = 0) : ‖w‖ ≤ 2 := by
  have h : ‖w‖^2 ≤ ‖w‖ + 1 := by
    rw [← norm_pow, show w^2 = -(w+1) by linear_combination hw, norm_neg]
    simpa using norm_add_le w 1
  nlinarith [norm_nonneg w]

private theorem nat_two : Major (2 : PowerSeries K) 2 := by simpa using (Major.nat (K := K) 2)
private theorem nat_three : Major (3 : PowerSeries K) 3 := by simpa using (Major.nat (K := K) 3)
private theorem nat_four : Major (4 : PowerSeries K) 4 := by simpa using (Major.nat (K := K) 4)

set_option maxHeartbeats 800000 in
private theorem H11_close {a : K} (ha : a^2+a+3 = 0) : Close (H11 (C a) X) (1/2) := by
  have h : Major (C a) 3 := (Major.const a).mono (root_bound (m := 3) (by decide) (by simpa using ha))
  have z := Major.variableX (K := K)
  have h₂ := nat_two (K := K)
  have h₃ := nat_three (K := K)
  have h₄ := nat_four (K := K)
  have h₁ := Major.one (K := K)
  have b₁ := (h.mul z).neg
  have b₂ := b₁.add ((h₂.neg.sub h).mul (z.pow 2))
  have b₃ := b₂.add ((h₂.neg.add h).mul (z.pow 3))
  have b₄ := b₃.add ((h₂.add (h₂.mul h)).mul (z.pow 4))
  have b₅ := b₄.add (h₄.mul (z.pow 5))
  have b₆ := b₅.sub ((h₂.mul h).mul (z.pow 6))
  have b₇ := b₆.add ((h₃.neg.sub h).mul (z.pow 7))
  have b₈ := b₇.add ((h₁.neg.add h).mul (z.pow 8))
  have b₉ := b₈.add ((h₁.add h).mul (z.pow 9))
  have b₁₀ := b₉.add (z.pow 10)
  unfold Close H11
  convert b₁₀.mono (show _ ≤ (1/2 : ℝ) from by norm_num) using 1
  ring

theorem den_close (f : Form K) : Close (f.den X) (1/2) := by
  cases f with
  | basic => rw [den, Close, sub_self]; exact Major.zero.mono (by norm_num)
  | positive a ha => exact H11_close ha
  | signed w hw =>
    have h := (Major.const w).mono (omega_bound hw)
    have z := Major.variableX (K := K)
    exact ((Close.of_add z).mul ((Close.of_add (h.mul (z.pow 3))).pow 3)).mono (by norm_num)

theorem num_close (f : Form K) {s : K} (hs : ‖s‖ ≤ 1/256) : Close (f.num (C s) X) (1/2) := by
  have z := Major.variableX (K := K)
  have sm := (((Major.const s).mono hs).pow 2).mul z
  cases f with
  | basic => exact (Close.of_add z).mono (by norm_num)
  | signed w hw =>
    have h := (Major.const w).mono (omega_bound hw)
    exact ((((Close.of_add (h.mul z)).pow 2).mul ((Close.of_add sm).pow 7)).mul
      (Close.of_add (h.mul sm))).mono (by norm_num)
  | positive a ha =>
    have h : Close (1 - (X : PowerSeries K) + X^2) (1/16 + (1/16)^2) := by
      rw [Close, show 1 - (X : PowerSeries K) + X^2 - 1 = -X + X^2 by ring]
      exact z.neg.add (z.pow 2)
    exact (h.mul ((Close.of_add sm).pow 5)).mono (by norm_num)

/-- Uniform exponential bound for the coefficients of `gₛ(sX)`. -/
theorem coeff_kernel (f : Form K) {s : K} (hs : ‖s‖ ≤ 1/256) (n : ℕ) :
    ‖coeff n (f.kernel s)‖ ≤ (16*‖s‖)^n := by
  let G := f.num (C s) X * (f.den X)⁻¹
  have hD : constantCoeff (f.den X) = 1 := by simpa using f.den_constant 1
  have hN : constantCoeff (f.num (C s) X) = 1 := by
    cases f <;> simp [num, signedNum, positiveNum, A, W]
  have hG : f.den X * G = f.num (C s) X := by
    unfold G
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by rw [hD]; exact one_ne_zero), mul_one]
  have hG₀ : constantCoeff G = 1 := by rw [show G = _ from rfl, map_mul, constantCoeff_inv, hN, hD]; simp
  have hq := quotient_bound (num_close f hs) (den_close f) hD hG₀ hG n
  have hC (k : K) : rescale s (C k) = C k := by
    ext i
    rw [coeff_rescale, coeff_C]
    split <;> simp_all
  have he : rescale s G = f.kernel s := by
    have hu : IsUnit (f.den (C s * X)) := by rw [isUnit_iff_constantCoeff, den_constant]; exact isUnit_one
    apply hu.mul_left_cancel
    rw [kernel_mul]
    have hh := congrArg (rescale s) hG
    rw [map_mul, map_den _ _ hC, map_num _ _ hC, hC, rescale_X] at hh
    exact hh
  rw [← he, coeff_rescale, norm_mul, norm_pow, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

end StrictStability.Fold.Form

