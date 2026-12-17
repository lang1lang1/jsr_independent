module

public import StrictStability.FoldCauchy
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! Holomorphic dependence of the recurrences and their cut logarithms. -/

noncomputable section
namespace StrictStability.Fold.Loss
open PowerSeries Metric

private def Hol (u : ℂ → PowerSeries ℂ) := ∀ i, Differentiable ℂ (fun s => coeff i (u s))

private theorem hol_const (z : PowerSeries ℂ) : Hol (fun _ => z) := fun _ => differentiable_const _
private theorem hol_var : Hol (fun s => C s) := by
  intro n
  simp only [coeff_C]
  by_cases hn : n = 0 <;> simp [hn]

variable {u v : ℂ → PowerSeries ℂ}

private theorem hol_add (hu : Hol u) (hv : Hol v) : Hol (fun s => u s + v s) := by
  intro n
  simp only [map_add]
  exact (hu n).add (hv n)

private theorem hol_sub (hu : Hol u) (hv : Hol v) : Hol (fun s => u s - v s) := by
  intro n
  simp only [map_sub]
  exact (hu n).sub (hv n)

private theorem hol_mul (hu : Hol u) (hv : Hol v) : Hol (fun s => u s * v s) := by
  intro n
  simp only [coeff_mul]
  exact Differentiable.fun_sum fun i _ => (hu i.1).fun_mul (hv i.2)

private theorem hol_pow (hu : Hol u) (k : ℕ) : Hol (fun s => u s ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact hol_const _
  | succ k ih => simp only [pow_succ]; exact hol_mul ih hu

private theorem hol_poly (f : Form ℂ) :
    Hol (fun s => f.num (C s) (C s * X)) ∧ Hol (fun s => f.den (C s * X)) := by
  cases f <;> constructor <;>
    simp only [Form.num, Form.den, signedNum, positiveNum, signedDen, Fold.W, A, H11] <;>
    with_reducible (repeat' first | exact hol_const _ | exact hol_var | apply hol_add | apply hol_sub | apply hol_mul | apply hol_pow)

private theorem hol_kernel (f : Form ℂ) : Hol f.kernel := by
  obtain ⟨hN,hD⟩ := hol_poly f
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he (s : ℂ) : coeff n (f.kernel s) = coeff n (f.num (C s) (C s*X)) -
        ∑ i ∈ Finset.range n, coeff i (f.kernel s)*coeff (n-i) (f.den (C s*X)) := by
      have h := congrArg (coeff n) (f.kernel_mul s)
      rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff, f.den_constant, mul_one] at h
      exact eq_sub_of_add_eq (by rwa [add_comm])
    simp only [he]
    refine (hN n).fun_sub (Differentiable.fun_sum fun i hi => ?_)
    exact (ih i (Finset.mem_range.mp hi)).fun_mul (hD _)

private theorem hol_double (f : Form ℂ) : Hol (fun z => double (f.kernel z)) := by
  intro n
  by_cases hn : 2 ∣ n
  · obtain ⟨i,rfl⟩ := hn
    simp only [double,coeff_expand_mul]; exact hol_kernel f i
  · simp only [double,coeff_expand_of_not_dvd _ _ _ hn]; exact differentiable_const _

private theorem hol_signed (f : Form ℂ) (x : ℕ → ℂ) : Hol (fun z => signedSeries (f.kernel z) x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he (s : ℂ) := (solves_iff (f.kernel_constant s)).mp (signedSeries_solves (f.kernel_constant s) x) n
    simp only [he]
    apply Differentiable.fun_sub
    · cases n with
      | zero => simp only [rhs_zero]; exact differentiable_const _
      | succ n => simp only [rhs_succ]; exact (differentiable_const _).fun_mul (ih n (by omega))
    · exact Differentiable.fun_sum fun i hi => (ih i (Finset.mem_range.mp hi)).fun_mul (hol_double f _)

def signedValue (f : Form ℂ) (x : Signs) (a : ℤ) (n : ℕ) (z : ℂ) :=
  coeff n (signedSeries (f.kernel z) (letters x a))

theorem norm_read_eq (f : Form ℂ) (x : Signs) (a : ℤ) (n : ℕ) (z : ℂ) :
    ‖read f z x a n‖ = ‖signedValue f x a n z‖ := by
  simp [read, entry, prefixSign, norm_prod, signedValue]

private theorem hker (f : Form ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1/4096) (i : ℕ) :
    ‖coeff i (f.kernel z)‖ ≤ (1/256:ℝ)^i :=
  (f.coeff_kernel (by linarith : ‖z‖ ≤ 1/256) i).trans (pow_le_pow_left₀ (by positivity) (by linarith) i)

theorem signedValue_ne (f : Form ℂ) (x : Signs) (a : ℤ) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/4096) :
    signedValue f x a n z ≠ 0 :=
  (ratios (hker f hz) (f.kernel_constant z) (letters x a) (norm_letters x a)).1 n

def cutQuot (f : Form ℂ) (x : Signs) (a : ℤ) (k m : ℕ) (z : ℂ) :=
  signedValue f x a (k+m) z / (signedValue f x a k z * signedValue f x (a+k) m z)

private theorem cutQuot_bound (f : Form ℂ) (x : Signs) (a : ℤ) (k m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/4096) :
    ‖cutQuot f x a k m z - 1‖ ≤ 1/2 := by
  apply cut_ratio (hker f hz) (f.kernel_constant z) (letters x a) (letters x (a+k))
    (norm_letters _ _) (norm_letters _ _) k _ m
  intro i
  simp [letters,add_assoc]

theorem hol_log_cut (f : Form ℂ) (x : Signs) (a : ℤ) (k m : ℕ) :
    DifferentiableOn ℂ (fun z => Complex.log (cutQuot f x a k m z)) (closedBall 0 (1/4096)) := by
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have hd (a : ℤ) (n : ℕ) : DifferentiableAt ℂ (signedValue f x a n) z := hol_signed f (letters x a) n z
  have hq : DifferentiableAt ℂ (cutQuot f x a k m) z :=
    (hd _ _).div ((hd _ _).mul (hd _ _)) (mul_ne_zero (signedValue_ne _ _ _ _ hz) (signedValue_ne _ _ _ _ hz))
  apply (hq.clog _).differentiableWithinAt
  have h := Complex.mem_slitPlane_of_norm_lt_one ((cutQuot_bound f x a k m hz).trans_lt (by norm_num))
  rwa [add_sub_cancel] at h

theorem log_cut_bound (f : Form ℂ) (x : Signs) (a : ℤ) (k m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/4096) :
    ‖Complex.log (cutQuot f x a k m z)‖ ≤ 1 := by
  have h := cutQuot_bound f x a k m hz
  have he := Complex.norm_log_one_add_half_le_self h
  rw [add_sub_cancel] at he
  linarith

end StrictStability.Fold.Loss
