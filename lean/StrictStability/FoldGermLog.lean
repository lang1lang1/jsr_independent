module

public import StrictStability.FoldGermLaw
public import StrictStability.FoldGermD

@[expose] public section

/-! Logarithmic increments as polynomials in the last-letter defect. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ
open PowerSeries
variable (f : Form ℂ) (x : Signs) (a : ℤ)

theorem D_le (n : ℕ) (s : Parameter) : ‖eval s (D f x a n)‖ ≤ 128*s.val := by
  have hs := s.property.1
  cases n with
  | zero => simp [D, hs.le]
  | succ n =>
    rw [D_sum,map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hn := norm_pos_iff.mpr (signedValue_ne f x a n (tiny s))
    have hk : ∀ j : ℕ, ‖coeff j (f.kernel s.val)‖ ≤ (16*s.val)^j := by
      have ht := tiny s
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at ht
      intro j
      simpa [Complex.norm_real,abs_of_pos hs] using f.coeff_kernel (show ‖(s.val:ℂ)‖ ≤ 1/256 by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]; linarith) j
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), (1/2:ℝ)^(n-i)*(64*s.val) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [term, map_mul, eval_gt, letter, eval_const, norm_mul, norm_letters, mul_one,
          Nat.add_sub_cancel, show n+1-i = n-i+1 by omega]
        have hq : ‖eval s (Y f x a i)‖ * ‖eval s (V f x a n)‖ ≤ 2^(n-i) := by
          change ‖signedValue f x a i s.val‖ * ‖(signedValue f x a n s.val)⁻¹‖ ≤ _
          rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hn]
          exact rat_bound _ _ _ _ _ _ (by omega)
        have hu : s.val ≤ 1/256 := by linarith [s.property.2]
        refine (mul_le_mul hq (dilated_bound hs.le hu hk _) (norm_nonneg _) (by positivity)).trans ?_
        rw [show (1/2:ℝ) = 2*(1/4) by norm_num,mul_pow]; exact le_of_eq (by ring)
      _ ≤ _ := by rw [← Finset.sum_mul]; nlinarith [geometric_half n]

def L (d : B) := d + const (1/2)*d^2 + const (1/3)*d^3 + const (1/4)*d^4

def Four.poly (q : Four) : B := const q.a*param + const q.b*param^2 + const q.c*param^3 + const q.d*param^4

theorem Four.cls_poly (q : Four) : cls q.poly = q.value := by
  simp only [Four.poly,Four.value,map_add,map_mul,map_pow]; rfl

set_option maxHeartbeats 2000000 in
theorem log_formula {d : B} {q : Four} (h : cls d = q.value) : cls (L d) = cls q.logSeries.poly := by
  rw [Four.cls_poly, L, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, h]
  have h2 : cplx (1/2)*2 = 1 := by rw [← map_ofNat cplx 2, ← map_mul]; norm_num
  have h3 : cplx (1/3)*3 = 1 := by rw [← map_ofNat cplx 3, ← map_mul]; norm_num
  simp only [Four.value, Four.logSeries, div_eq_mul_inv, one_mul, map_mul, map_pow, map_add, ← RingHom.comp_apply]
  ring_nf
  simp only [fifth,pow_gone fifth 6 (by decide),pow_gone fifth 7 (by decide),pow_gone fifth 8 (by decide),pow_gone fifth 9 (by decide),pow_gone fifth 10 (by decide),pow_gone fifth 11 (by decide),pow_gone fifth 12 (by decide),pow_gone fifth 13 (by decide),pow_gone fifth 14 (by decide),pow_gone fifth 15 (by decide),pow_gone fifth 16 (by decide),zero_mul,mul_zero,add_zero]
  linear_combination (cplx q.a*cplx q.b*z^3+cplx q.a*cplx q.c*z^4)*h2 + cplx q.a^2*cplx q.b*z^4*h3

theorem log_error (n : ℕ) (s : Parameter) :
    ‖-Complex.log (1-eval s (D f x a n)) - eval s (L (D f x a n))‖ ≤ 128^5*s.val^5 := by
  let d := eval s (D f x a n)
  have hd : ‖d‖ ≤ 128*s.val := D_le _ _ _ _ _
  have hu : ‖d‖ ≤ 1/2 := by linarith [s.property.2]
  have ht := Complex.norm_log_sub_logTaylor_le 4 (show ‖-d‖ < 1 by rw [norm_neg]; linarith)
  have he : eval s (L (D f x a n)) = -Complex.logTaylor (4+1) (-d) := by
    simp only [L, map_add, map_mul, map_pow, eval_const, Complex.logTaylor,Finset.sum_range_succ]
    norm_num [d]; ring
  rw [he, neg_sub_neg, norm_sub_rev, sub_eq_add_neg]
  refine ht.trans ?_
  rw [norm_neg, ← mul_pow]
  have h' : (1-‖d‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  norm_num only [Nat.cast_ofNat, Nat.cast_succ, Nat.reduceAdd]
  have h5 := pow_le_pow_left₀ (norm_nonneg d) hd 5
  have hd5 : 0 ≤ ‖d‖^5 := by positivity
  linarith only [hd5, h5, mul_le_mul_of_nonneg_left h' hd5]


theorem first_log (n : ℕ) :
    cls (param^3 * L (D f x a (n+2))) = cls (param^4 * const ((data f).a * adj x a n)) := by
  have h := law f x a
  let d := cls (D f x a (n+2))
  let u := cls (H f x a (n+1))
  have hs : z^4*d = 0 := h.small _
  have hu : z^4*u = z^4 := by
    unfold u
    linear_combination z^4 * h.unit (n+1) + cls (H f x a (n+1)) * h.small (n+1)
  have hd : z^3*d = z^4*cplx (data f).a*cplx (adj x a n) := by
    have hf : z^3*d = z^4*cplx (data f).a*cplx (adj x a n)*u := h.first n
    linear_combination hf + cplx (data f).a*cplx (adj x a n)*hu
  have he : z^3*d^2 = 0 := by linear_combination d*hd + cplx (data f).a*cplx (adj x a n)*hs
  rw [map_mul, map_pow, map_mul, map_pow, L, map_add, map_add, map_add, map_mul, map_mul, map_mul,
    map_pow, map_pow, map_pow, map_mul, map_mul]
  change z^3*(d + cls (const (1/2))*d^2 + cls (const (1/3))*d^3 + cls (const (1/4))*d^4) =
    z^4*(cplx (data f).a*cplx (adj x a n))
  linear_combination hd + (cls (const (1/2)) + cls (const (1/3))*d + cls (const (1/4))*d^2)*he

end StrictStability.Fold.Loss.Germ
