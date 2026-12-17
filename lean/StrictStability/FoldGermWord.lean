module

public import StrictStability.FoldGermRec
public import StrictStability.FoldAnalyticCut

@[expose] public section

/-! Bounded representatives of the prefix ratios and their exact recurrence. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ
open PowerSeries

variable (f : Form ℂ) (x : Signs) (a : ℤ)

theorem tiny (s : Parameter) : ‖(s.val : ℂ)‖ ≤ 1/4096 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos s.property.1]; linarith [s.property.2]

theorem rat_bound (s : Parameter) (i j : ℕ) (hi : i ≤ j) :
    ‖signedValue f x a i s.val‖ ≤ 2^(j-i)*‖signedValue f x a j s.val‖ := by
  apply (ratios (g := f.kernel (s.val : ℂ)) _ (f.kernel_constant _) (letters x a) (norm_letters x a)).2 i j hi
  intro k
  have ht := tiny s
  exact (f.coeff_kernel (show ‖(s.val : ℂ)‖ ≤ 1/256 by linarith) k).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

private theorem Y_zero (s : Parameter) : signedValue f x a 0 s.val = 1 := by
  have h := f.kernel_constant (s.val : ℂ)
  simpa [signedValue] using (solves_iff h).mp (signedSeries_solves h (letters x a)) 0

theorem Y_bound (s : Parameter) (n : ℕ) : ‖signedValue f x a n s.val‖ ≤ 2^n := by
  induction n with
  | zero => simp [Y_zero]
  | succ n ih =>
    have ht := tiny s
    have h : |‖signedValue f x a (n+1) s.val‖ - ‖signedValue f x a n s.val‖| ≤
        128*(1/4096)*‖signedValue f x a n s.val‖ := by
      apply (consecutive_bound (by norm_num : (0:ℝ) ≤ 1/4096) (by norm_num)
        (f.kernel_constant (s.val : ℂ)) _ (norm_letters x a) n).2
      exact fun i => (f.coeff_kernel (show ‖(s.val : ℂ)‖ ≤ 1/256 by linarith) i).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    rw [pow_succ]; linarith [(abs_le.mp h).2, show (0:ℝ) < 2^n by positivity]

def Y (n : ℕ) : B := ⟨fun s => signedValue f x a n s.val, 2^n, fun s => Y_bound f x a s n⟩
def V (n : ℕ) : B := ⟨fun s => (signedValue f x a n s.val)⁻¹, 2^n, by
  intro s
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (signedValue_ne _ _ _ _ (tiny s)))]
  simpa [Y_zero, mul_comm] using rat_bound f x a s 0 n (by omega)⟩

abbrev letter (x : Signs) (a : ℤ) (n : ℕ) := const (letters x a n)

def H (n : ℕ) := if n = 0 then (1:B) else Y f x a (n-1) * letter x a n * V f x a n

def D (n : ℕ) := if n = 0 then (0:B) else 1 - Y f x a n * letter x a n * V f x a (n-1)

theorem YV (n : ℕ) : Y f x a n * V f x a n = 1 := by
  apply Germ.ext; intro s; rw [map_mul, map_one]
  exact mul_inv_cancel₀ (signedValue_ne f x a n (tiny s))

theorem letter_sq (n : ℕ) : letter x a n ^ 2 = 1 := by
  rw [letter, ← map_pow, sq_letters, map_one]

theorem inverse (n : ℕ) : (1-D f x a n)*H f x a n = 1 := by
  cases n with
  | zero => simp [D,H]
  | succ n =>
    simp only [D,H,Nat.succ_ne_zero,↓reduceIte, Nat.add_sub_cancel, sub_sub_cancel]
    rw [show ∀ (u v w r t : B), (u*v*w)*(r*v*t) = (u*t)*(r*w)*v^2 by intros; ring,
      YV, YV, letter_sq, one_mul, one_mul]

def adj (x : Signs) (a : ℤ) (i : ℕ) : ℂ := letters x a (i+1) * letters x a (i+2)

def gt (k : ℕ) : B := if 2 ∣ k then g f (k/2) else 0

theorem eval_gt (s : Parameter) (k : ℕ) : eval s (gt f k) = coeff k (double (f.kernel s.val)) := by
  rw [gt]; split
  · rename_i h; obtain ⟨j,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), double, coeff_expand_mul]; rfl
  · rename_i h; rw [map_zero, double, coeff_expand_of_not_dvd _ _ _ h]

def term (n i : ℕ) : B := Y f x a i * letter x a n * V f x a (n-1) * gt f (n-i)

theorem D_sum (n : ℕ) : D f x a n = ∑ i ∈ Finset.range n, term f x a n i := by
  cases n with
  | zero => simp [D]
  | succ n =>
    have h : Y f x a (n+1) = letter x a (n+1) * Y f x a n -
        ∑ i ∈ Finset.range (n+1), Y f x a i * gt f (n+1-i) := by
      apply Germ.ext; intro s
      simp only [map_sub,map_mul,map_sum,eval_gt,letter,eval_const]
      have hh := f.kernel_constant (s.val : ℂ)
      have he := (solves_iff hh).mp (signedSeries_solves hh (letters x a)) (n+1)
      rw [rhs_succ] at he; exact he
    simp only [D, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h, sub_mul, Finset.sum_mul]
    rw [show ∀ (q l v : B), l*q*l*v = l^2*(q*v) by intros; ring, letter_sq, YV,one_mul, sub_sub_cancel]
    apply Finset.sum_congr rfl
    intro i _; unfold term; rw [Nat.add_sub_cancel]; ring

end StrictStability.Fold.Loss.Germ
