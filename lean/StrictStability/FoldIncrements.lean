module

public import StrictStability.FoldGermLog
public import StrictStability.FoldAssemble

@[expose] public section

/-! Real increments of the two weighted logarithms. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ
variable (f : Form ℂ) (x : Signs) (a : ℤ) (n : ℕ)

def inc (s : Parameter) := (-Complex.log (1-eval s (D f x a n))).re

theorem inc_eq (s : Parameter) : inc f x a (n+1) s =
    Real.log ‖signedValue f x a n s.val‖ - Real.log ‖signedValue f x a (n+1) s.val‖ := by
  simp only [inc,Complex.neg_re,Complex.log_re,D,Nat.succ_ne_zero,↓reduceIte,
    Nat.add_sub_cancel,map_sub,map_one,sub_sub_cancel,map_mul,letter,eval_const,norm_mul,
    norm_letters,mul_one]
  change -Real.log (‖signedValue f x a (n+1) s.val‖ * ‖(signedValue f x a n s.val)⁻¹‖) = _
  have hn (i : ℕ) := norm_ne_zero_iff.mpr (signedValue_ne f x a i (tiny s))
  rw [norm_inv, Real.log_mul (hn _) (inv_ne_zero (hn _)), Real.log_inv]; ring

theorem loss_inc (p j : ℕ) (s : Parameter) :
    losses f p j s.val x a (n+1) - losses f p j s.val x a n =
      p*inc .basic x a (n+1) s + 2*inc (Form.bar^[j] f) x a (n+1) s := by
  have hn (g : Form ℂ) (i : ℕ) := norm_ne_zero_iff.mpr (signedValue_ne g x a i (tiny s))
  have hw (g : Form ℂ) (i : ℕ) : Real.log (weight g (s.val : ℂ) p x a i) =
      p*Real.log ‖signedValue .basic x a i s.val‖ + 2*Real.log ‖signedValue g x a i s.val‖ := by
    rw [weight, norm_read_eq, norm_read_eq, Real.log_mul (pow_ne_zero _ (hn _ _))
      (pow_ne_zero _ (hn _ _)), Real.log_pow, Real.log_pow]; norm_num
  simp only [losses,hw,inc_eq]; ring

theorem inc_approx {k : ℕ} (hk : k ≤ 5) (P : Parameter → ℂ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖eval s (L (D f x a n)) - P s‖ ≤ C*s.val^k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |inc f x a n s - (P s).re| ≤ C*s.val^k := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨128^5+C,by positivity,fun s => ?_⟩
  rw [inc, ← Complex.sub_re,add_mul]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le_norm_sub_add_norm_sub _ (eval s (L (D f x a n))) _).trans
    (add_le_add ((log_error f x a n s).trans ?_) (hc s)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s.property.1.le (small_le s) hk) (by positivity)

theorem inc_linear : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Parameter,
    |inc f x a (n+2) s - ((data f).a * adj x a n).re * s.val| ≤ C*s.val^2 := by
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Parameter,
      ‖eval s (L (D f x a (n+2))) - (data f).a * adj x a n * s.val‖ ≤ C*s.val^2 by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using
      inc_approx f x a (n+2) (by decide : 2 ≤ 5) (fun s => (data f).a * adj x a n * s.val) h
  obtain ⟨C,hC,hc⟩ := close (first_log f x a n)
  refine ⟨C,hC,fun s => ?_⟩
  specialize hc s
  simp only [map_mul,map_pow,eval_param,eval_const] at hc
  rw [show ∀ u v w : ℂ, u^3*v-u^4*w = u^3*(v-w*u) by intros; ring, norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.property.1] at hc
  apply le_of_mul_le_mul_left _ (pow_pos s.property.1 3)
  exact hc.trans_eq (by ring)

def window (f : Form ℂ) (x : Signs) (a : ℤ) (n : ℕ) : Four :=
  (localFour (data f) (adj x a (n+6)) (adj x a (n+5)) (adj x a (n+4))
    (adj x a (n+3)) (adj x a (n+2)) (adj x a (n+1)) (adj x a n)).logSeries

theorem inc_window : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Parameter,
    |inc f x a (n+8) s - (eval s (window f x a n).poly).re| ≤ C*s.val^5 :=
  inc_approx f x a (n+8) le_rfl _ (close (log_formula ((law f x a).expand n)))

end StrictStability.Fold.Loss.Germ
