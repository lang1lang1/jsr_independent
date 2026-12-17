module

public import StrictStability.FoldHolomorphic

@[expose] public section

/-! Uniform bounds for the fourth-order jets and the error of splitting a word. -/

noncomputable section
namespace StrictStability.Fold.Loss
open Metric

private def cutLog (f : Form ℂ) (p : ℕ) (x : Signs) (a : ℤ) (k m : ℕ) (z : ℂ) :=
  -(p:ℂ)*Complex.log (cutQuot .basic x a k m z) - 2*Complex.log (cutQuot f x a k m z)

private theorem cutLog_diff (f : Form ℂ) (p : ℕ) (x : Signs) (a : ℤ) (k m : ℕ) :
    DifferentiableOn ℂ (cutLog f p x a k m) (closedBall 0 (1/4096)) :=
  ((differentiable_const _).differentiableOn.mul (hol_log_cut .basic x a k m)).sub
    ((differentiable_const _).differentiableOn.mul (hol_log_cut f x a k m))

private theorem cutLog_bound (f : Form ℂ) {p : ℕ} (hp : p ≤ 4) (x : Signs) (a : ℤ) (k m : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1/4096) : ‖cutLog f p x a k m z‖ ≤ 6 := by
  unfold cutLog
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_ofNat]
  have hp' : (p:ℝ) ≤ 4 := by exact_mod_cast hp
  linarith [mul_le_mul_of_nonneg_left (log_cut_bound .basic x a k m hz) (Nat.cast_nonneg (α := ℝ) p),
    log_cut_bound f x a k m hz]

private theorem cutLog_real (f : Form ℂ) (p : ℕ) (x : Signs) (a : ℤ) (k m : ℕ) (s : ℝ) (hs : Small s) :
    (cutLog f p x a k m s).re = -Real.log (weight f (s : ℂ) p x a (k+m)) -
      -Real.log (weight f (s : ℂ) p x a k) - -Real.log (weight f (s : ℂ) p x (a+k) m) := by
  have hz : ‖(s:ℂ)‖ ≤ 1/4096 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; linarith [hs.2]
  have hn (g : Form ℂ) (b : ℤ) (n : ℕ) : ‖signedValue g x b n s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (signedValue_ne _ _ _ _ hz)
  have hw (b : ℤ) (n : ℕ) : Real.log (weight f (s : ℂ) p x b n) =
      p * Real.log ‖signedValue .basic x b n s‖ + 2 * Real.log ‖signedValue f x b n s‖ := by
    rw [weight, norm_read_eq, norm_read_eq, Real.log_mul (pow_ne_zero _ (hn _ _ _))
      (pow_ne_zero _ (hn _ _ _)), Real.log_pow, Real.log_pow]
    norm_num
  have hq (g : Form ℂ) : (Complex.log (cutQuot g x a k m s)).re =
      Real.log ‖signedValue g x a (k+m) s‖ - (Real.log ‖signedValue g x a k s‖ +
        Real.log ‖signedValue g x (a+k) m s‖) := by
    rw [Complex.log_re, cutQuot, norm_div, norm_mul, Real.log_div (hn _ _ _)
      (mul_ne_zero (hn _ _ _) (hn _ _ _)), Real.log_mul (hn _ _ _) (hn _ _ _)]
  simp only [cutLog, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im, hq, hw]
  norm_num
  ring

private def difference (A B D : Jet) : Jet := ⟨A.q-B.q-D.q, A.u-B.u-D.u, A.v-B.v-D.v⟩

private theorem diff_remainder (L M N : ℝ → ℝ) (A B D : Jet) (s : ℝ) :
    remainder (fun t => L t - M t - N t) (difference A B D) s =
      remainder L A s - remainder M B s - remainder N D s := by
  simp only [remainder, Jet.eval, difference]; ring

private theorem diff_expands {L M N : ℝ → ℝ} {A B D : Jet}
    (hl : Expands L A) (hm : Expands M B) (hn : Expands N D) :
    Expands (fun t => L t - M t - N t) (difference A B D) := by
  obtain ⟨c,hc,he⟩ := hl
  obtain ⟨d,hd,hf⟩ := hm
  obtain ⟨e,hee,hg⟩ := hn
  refine ⟨c+d+e,by positivity,fun s hs => ?_⟩
  rw [diff_remainder]
  refine (abs_sub ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
  linarith [he s hs,hf s hs,hg s hs]

variable {f : Form ℂ} {p : ℕ} {J : Jets}

private theorem cut_estimate (hp : p ≤ 4)
    (ha : ∀ j x a n, Expands (fun s => losses f p j s x a n) (J j x a n))
    (j : ℕ) (x : Signs) (a : ℤ) (k m : ℕ) :
    let D := difference (J j x a (k+m)) (J j x a k) (J j x (a+k) m)
    |D.q| ≤ 2^51 ∧ |D.u| ≤ 2^51 ∧ |D.v| ≤ 2^51 ∧ ∀ s, Small s →
      |tail (losses f p) J j s x a (k+m) - tail (losses f p) J j s x a k -
       tail (losses f p) J j s x (a+k) m| ≤ 2^65*s^5 := by
  let g := Form.bar^[j] f
  have h := cauchy_jet (cutLog_diff g p x a k m) (cutLog_bound g hp x a k m)
    (cutLog_real g p x a k m) (diff_expands (ha j x a (k+m)) (ha j x a k) (ha j x (a+k) m))
  exact ⟨h.1,h.2.1,h.2.2.1,fun s hs => by
    have h' := h.2.2.2 s hs
    rw [diff_remainder] at h'
    exact h'⟩

theorem analytic_cut (hp : p ≤ 4)
    (ha : ∀ j x a n, Expands (fun s => losses f p j s x a n) (J j x a n)) :
    ∀ j s, Small s → ∀ x a n k, k ≤ n →
      tail (losses f p) J j s x a k + tail (losses f p) J j s x (a+k) (n-k) - 2^65*s^5 ≤
        tail (losses f p) J j s x a n := by
  intro j s hs x a n k hk
  have h := (abs_le.mp ((cut_estimate hp ha j x a k (n-k)).2.2.2 s hs)).1
  rw [Nat.add_sub_of_le hk] at h
  linarith

private theorem unit_vanish
    (ha : ∀ j x a n, Expands (fun s => losses f p j s x a n) (J j x a n))
    (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ) (hn : n ≤ 1) :
    (J j x a n).q = 0 ∧ (J j x a n).u = 0 ∧ (J j x a n).v = 0 := by
  have he (t : ℝ) : losses f p j t x a n = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp [losses, weight]
  obtain ⟨C,hC,hc⟩ := ha j x a n
  simp only [remainder, he, zero_sub, abs_neg, Jet.eval] at hc
  exact jet_unique hC hc

theorem jet_linear_bound (hp : p ≤ 4)
    (ha : ∀ j x a n, Expands (fun s => losses f p j s x a n) (J j x a n))
    (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ) :
    |(J j x a n).q| ≤ n*2^51 ∧ |(J j x a n).u| ≤ n*2^51 ∧ |(J j x a n).v| ≤ n*2^51 := by
  induction n with
  | zero =>
    obtain ⟨hq,hu,hv⟩ := unit_vanish ha j x a 0 (by decide)
    simp [hq,hu,hv]
  | succ n ih =>
    obtain ⟨hq,hu,hv⟩ := unit_vanish ha j x (a+n) 1 (by decide)
    obtain ⟨h₁,h₂,h₃,_⟩ := cut_estimate hp ha j x a n 1
    simp only [difference,hq,hu,hv,sub_zero,abs_le] at h₁ h₂ h₃
    simp only [abs_le, Nat.cast_succ] at ih ⊢
    exact ⟨by constructor <;> linarith, by constructor <;> linarith, by constructor <;> linarith⟩

theorem jet_short_bound (hp : p ≤ 4)
    (ha : ∀ j x a n, Expands (fun s => losses f p j s x a n) (J j x a n))
    (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ) (hn : n ≤ 7) :
    |(J j x a n).q| ≤ 2^56 ∧ |(J j x a n).u| ≤ 2^56 ∧ |(J j x a n).v| ≤ 2^56 := by
  obtain ⟨hq,hu,hv⟩ := jet_linear_bound hp ha j x a n
  have h : (n : ℝ) ≤ 7 := by exact_mod_cast hn
  exact ⟨by linarith,by linarith,by linarith⟩

theorem analytic_increment_exists (hp : p ≤ 4) (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ)
    (hl : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Small s →
        |losses f p j s x a (n+1) - losses f p j s x a n| ≤ C*s^2) :
    ∃ J, Expands (fun s => losses f p j s x a (n+1) - losses f p j s x a n) J := by
  let g := Form.bar^[j] f
  refine cauchy_exists (cutLog_diff g p x a n 1) (cutLog_bound g hp x a n 1) ?_ hl
  intro s hs
  have he := cutLog_real g p x a n 1 s hs
  have hunit : weight g (s:ℂ) p x (a+n) 1 = 1 := by simp [weight]
  rw [hunit,Real.log_one,neg_zero,sub_zero] at he
  exact he

end StrictStability.Fold.Loss
