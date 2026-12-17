module

public import StrictStability.FoldGermWord

@[expose] public section

/-! Localization of the ratio recursion at degrees one through four. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ
open Finset
variable (f : Form ℂ) (x : Signs) (a : ℤ)

private def Q (n i : ℕ) : B := Y f x a i * letter x a n * V f x a (n-1)

theorem adjacent_sq (n : ℕ) : adj x a n ^ 2 = 1 := by rw [adj,mul_pow,sq_letters,sq_letters,one_mul]

theorem adjacent_pm (n : ℕ) : adj x a n = pm (adjacent (forward x (a+1)) n) := by
  have he : ∀ b c : Bool, (sign b : ℂ) * sign c = pm (b == c) := by
    intro b c; cases b <;> cases c <;> simp [sign,pm]
  simp only [adj, letters, he, adjacent, forward]
  rw [show a+↑(n+1 : ℕ) = a+1+↑n by omega,show a+↑(n+2 : ℕ) = a+1+↑(n+1 : ℕ) by omega]

private theorem Q_first (n : ℕ) : Q f x a (n+2) n = const (adj x a n) * H f x a (n+1) := by
  simp only [Q,H,adj,map_mul,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,show n+2-1=n+1 by omega]
  linear_combination -(Y f x a n * letter x a (n+2) * V f x a (n+1)) * letter_sq x a (n+1)

private theorem Q_next (n i : ℕ) : Q f x a (n+3) i = Q f x a (n+1) i *
    const (adj x a (n+1)) * H f x a (n+2) * H f x a (n+1) := by
  simp only [Q,H,adj,map_mul,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,show n+2-1=n+1 by omega]
  symm
  calc
    _ = Y f x a i * letter x a (n+3) * V f x a (n+2) *
        (Y f x a n*V f x a n) * (Y f x a (n+1)*V f x a (n+1)) *
        letter x a (n+1)^2 * letter x a (n+2)^2 := by ring
    _ = _ := by rw [YV,YV,letter_sq,letter_sq]; simp

theorem scaled_zero (i j : ℕ) (hi : 5 ≤ i+j) : z^i * cls (g f j) = 0 := by
  rw [z,← map_pow,← map_mul]
  apply zero_of_bound hi (16^j)
  intro s
  rw [map_mul,map_pow,eval_param,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.property.1]
  have h := f.coeff_kernel (show ‖(s.val : ℂ)‖ ≤ 1/256 by linarith [tiny s]) j
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.property.1,mul_pow] at h
  rw [pow_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg s.property.1.le _)

private theorem scale_D (n k m : ℕ) (hk : 5 ≤ k + (m+2)/2) (hm : Even m) :
    z^k * cls (D f x a (n+m)) = ∑ i ∈ range m,
      cls (Q f x a (n+m) (n+i)) * (z^k * cls (gt f (m-i))) := by
  rw [D_sum, sum_range_add, map_add, map_sum, map_sum, mul_add, mul_sum, mul_sum]
  have he (i : ℕ) (hi : i ∈ range n) : z^k * cls (term f x a (n+m) i) = 0 := by
    have hi' := mem_range.mp hi
    rw [term, map_mul, mul_left_comm, gt]
    split
    · rename_i hd
      obtain ⟨r,hr⟩ := hm
      obtain ⟨l,hl⟩ := hd
      rw [scaled_zero f k _ (by omega),mul_zero]
    · rw [map_zero,mul_zero,mul_zero]
  rw [sum_eq_zero he, zero_add]
  apply sum_congr rfl
  intro i _; rw [term, Nat.add_sub_add_left, map_mul, mul_left_comm]; rfl

set_option maxHeartbeats 2500000 in
theorem law : Law (data f) (adj x a) (fun n => cls (D f x a n)) (fun n => cls (H f x a n)) := by
  refine ⟨fun n => ?_, adjacent_sq x a, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg cls (inverse f x a n)
  · intro n; simpa using scale_D f x a n 4 0 (by decide) (by decide)
  all_goals obtain ⟨h1,h2,h3,h4⟩ := coeffs f
  · intro n
    have h := scale_D f x a n 3 2 (by decide) (by decide)
    norm_num [sum_range_succ,gt] at h
    rw [h]
    rw [h1]
    rw [Q_first f x a n]
    simp only [map_mul, ← RingHom.comp_apply]
    ring_nf
    simp [pow_gone fifth 6 (by decide)]
  · intro n
    have h := scale_D f x a n 2 4 (by decide) (by decide)
    norm_num [sum_range_succ,gt] at h
    rw [h]
    rw [h1, h2]
    rw [Q_first f x a (n+2)]
    rw [Q_next f x a (n+1) n, Q_first f x a n]
    simp only [map_mul, ← RingHom.comp_apply]
    ring_nf
    simp [fifth, pow_gone fifth 6 (by decide)]
  · intro n
    have h := scale_D f x a n 1 6 (by decide) (by decide)
    norm_num [sum_range_succ,gt] at h
    rw [h]
    rw [h1, h2, h3]
    rw [Q_first f x a (n+4)]
    rw [Q_next f x a (n+3) (n+2), Q_first f x a (n+2)]
    simp only [map_mul, ← RingHom.comp_apply]
    ring_nf
    simp [fifth]
  · intro n
    have h := scale_D f x a n 0 8 (by decide) (by decide)
    norm_num [sum_range_succ,gt] at h
    rw [h]
    rw [h1, h2, h3, h4]
    rw [Q_first f x a (n+6)]
    rw [Q_next f x a (n+5) (n+4), Q_first f x a (n+4)]
    rw [Q_next f x a (n+5) n, Q_next f x a (n+3) n, Q_next f x a (n+1) n, Q_first f x a n]
    simp only [map_mul, ← RingHom.comp_apply]
    ring

end StrictStability.Fold.Loss.Germ
