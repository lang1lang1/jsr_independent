module

public import StrictStability.FoldIncrements

@[expose] public section

/-! The weighted logarithms have the required expansion at every scale. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ
variable {f : Form ℂ} {p : ℕ} {pos : Bool} (h : Kind pos f p)

private theorem weighted {A B U V C D s : ℝ} (p : ℕ) (ha : |A-U| ≤ C*s) (hb : |B-V| ≤ D*s) :
    |(p*A+2*B) - (p*U+2*V)| ≤ (p*C+2*D)*s := by
  rw [show (p*A+2*B) - (p*U+2*V) = p*(A-U)+2*(B-V) by ring, add_mul, mul_assoc, mul_assoc]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg p),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) (mul_le_mul_of_nonneg_left hb (by norm_num))

private theorem eval_poly (q : Four) (s : Parameter) :
    (eval s q.poly).re = q.a.re*s.val + q.b.re*s.val^2 + q.c.re*s.val^3 + q.d.re*s.val^4 := by
  simp only [Four.poly,map_add,map_mul,map_pow,eval_const,eval_param,← Complex.ofReal_pow,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

include h

theorem Kind.iter (j : ℕ) : Kind pos (Form.bar^[j] f) p := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.bar

theorem Kind.window_eq (x : Signs) (a : ℤ) (n : ℕ) (s : Parameter) :
    p*(eval s (window .basic x a n).poly).re + 2*(eval s (window f x a n).poly).re =
      (windowJet pos x a n).eval s.val := by
  let y := adjacent (forward x (a+1))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.combine (y (n+6)) (y (n+5)) (y (n+4)) (y (n+3)) (y (n+2)) (y (n+1)) (y n)
  rw [eval_poly,eval_poly,windowJet,Jet.eval,← (Loss.expansion pos (forward x (a+1))).1 n]
  simp only [window,adjacent_pm,coeff3,coeff4]
  unfold y at h₁ h₂ h₃ h₄
  linear_combination s.val*h₁ + s.val^2*h₂ + s.val^3*h₃ + s.val^4*h₄

theorem Kind.long (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ) : Expands
    (fun s => losses f p j s x a (n+8) - losses f p j s x a (n+7)) (windowJet pos x a n) := by
  obtain ⟨C,hC,hc⟩ := inc_window .basic x a n
  obtain ⟨E,hE,he⟩ := inc_window (Form.bar^[j] f) x a n
  refine ⟨p*C+2*E,by positivity,fun s hs => ?_⟩
  let t : Parameter := ⟨s,hs⟩
  have hw := weighted p (hc t) (he t)
  rw [(h.iter j).window_eq, ← loss_inc f x a (n+7) p j t] at hw
  exact hw

theorem Kind.quadratic (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Small s → |losses f p j s x a (n+1) - losses f p j s x a n| ≤ C*s^2 := by
  cases n with
  | zero => exact ⟨0,le_rfl,fun s _ => by simp [losses,weight]⟩
  | succ n =>
    obtain ⟨C,hC,hc⟩ := inc_linear .basic x a n
    obtain ⟨E,hE,he⟩ := inc_linear (Form.bar^[j] f) x a n
    refine ⟨p*C+2*E,by positivity,fun s hs => ?_⟩
    let t : Parameter := ⟨s,hs⟩
    have hw := weighted p (hc t) (he t)
    have h₁ := ((h.iter j).combine (adjacent (forward x (a+1)) n) true true true true true true).1
    simp only [localFour,Four.logSeries,d1,← adjacent_pm] at h₁
    rw [← loss_inc f x a (n+1) p j t,← mul_assoc,← mul_assoc,← add_mul,h₁,zero_mul,sub_zero] at hw
    exact hw

theorem Kind.expansion : ∃ J, Expansion pos (losses f p) J := by
  have hp : p ≤ 4 := by cases f <;> simp [Kind] at h <;> omega
  exact assemble hp (fun j x a n _ => analytic_increment_exists hp j x a n (h.quadratic j x a n)) h.long

end StrictStability.Fold.Loss.Germ
