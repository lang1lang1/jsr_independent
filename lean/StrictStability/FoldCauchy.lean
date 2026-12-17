module

public import StrictStability.FoldCut
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-! Cauchy estimates for the real part of a bounded analytic cut logarithm. -/

noncomputable section
namespace StrictStability.Fold.Loss
open Metric

private theorem taylor {H : ℂ → ℂ}
    (hd : DifferentiableOn ℂ H (closedBall 0 (1/4096)))
    (hb : ∀ z, ‖z‖ ≤ 1/4096 → ‖H z‖ ≤ 6) :
    ∃ h : ℕ → ℝ, (∀ n, |h n| ≤ 6*4096^n) ∧ ∀ s, Small s →
      |(H s).re - (h 0 + h 1*s + h 2*s^2 + h 3*s^3 + h 4*s^4)| ≤ 2^65*s^5 := by
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n H 0
  let h (n : ℕ) := (a n).re
  have hbound (n : ℕ) : |h n| ≤ 6*4096^n := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have h₀ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (by norm_num : (0:ℝ) < 1/4096) (hd.diffContOnCl_ball (by exact Set.Subset.rfl))
      (fun z hz => hb z (by simpa [mem_sphere, dist_zero_right] using le_of_eq (mem_sphere.mp hz)))
    rw [show a n = _ from rfl, norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans ?_
    have hn : 0 < (n.factorial : ℝ) := by positivity
    rw [div_pow, one_pow]
    field_simp
    exact le_rfl
  refine ⟨h,hbound,fun s hs => ?_⟩
  have hs₀ := hs.1
  have hs₁ : 4096*s ≤ 1/2 := by linarith [hs.2]
  have hsum : HasSum (fun n => h n*s^n) (H s).re := by
    have hm : (s : ℂ) ∈ ball 0 (1/4096) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀]; linarith
    have ht := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball (hd.mono ball_subset_closedBall) hm)
    refine ht.congr_fun (fun n => ?_)
    simp only [smul_eq_mul, sub_zero]
    rw [show (n.factorial : ℂ)⁻¹ * ((s : ℂ)^n * iteratedDeriv n H 0) = a n * ↑(s^n) by
      unfold a; rw [Complex.ofReal_pow]; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp [h]
  have ht := (hasSum_nat_add_iff' 5).mpr hsum
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (6*4096^5*s^5)
  have he := ht.norm_le_of_bounded hg (by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < s^(i+5))]
    refine (mul_le_mul_of_nonneg_right (hbound _) (by positivity)).trans ?_
    rw [pow_add, pow_add]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs₁ i)
      (by positivity : 0 ≤ 6 * 4096^5*s^5)
    rw [mul_pow] at hh
    linarith)
  simp only [Real.norm_eq_abs, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    mul_one, pow_one] at he
  linarith [show 0 < s^5 by positivity]

private theorem unique_five {a b c d e C : ℝ} (hC : 0 ≤ C)
    (he : ∀ s, Small s → |a+b*s+c*s^2+d*s^3+e*s^4| ≤ C*s^5) :
    c = 0 ∧ d = 0 ∧ e = 0 ∧ a = 0 ∧ b = 0 := by
  have hlow (s : ℝ) (hs : Small s) :
      |a*s^2+b*s^3+c*s^4| ≤ (C+|d|+|e|)*s^5 := by
    have hs₀ := hs.1
    have hs₁ : s ≤ 1 := by linarith [hs.2]
    rw [show a*s^2+b*s^3+c*s^4 = (a+b*s+c*s^2+d*s^3+e*s^4)*s^2 - d*s^5 - e*s^6 by ring]
    refine (abs_sub ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
    simp only [abs_mul, abs_of_pos hs₀, abs_pow]
    have h₇ := mul_le_mul_of_nonneg_right (he s hs) (sq_nonneg s)
    have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs₀.le hs₁ (by decide : 5 ≤ 6)) (abs_nonneg e)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs₀.le hs₁ (by decide : 5 ≤ 7)) hC]
  obtain ⟨ha,hb,hc⟩ := jet_unique (by positivity) hlow
  subst a b
  obtain ⟨_,hd,he'⟩ := jet_unique (a := c) (b := d) (c := e) hC (by simpa using he)
  exact ⟨hc,hd,he',rfl,rfl⟩

theorem cauchy_jet {H : ℂ → ℂ} {L : ℝ → ℝ} {J : Jet}
    (hd : DifferentiableOn ℂ H (closedBall 0 (1/4096)))
    (hb : ∀ z, ‖z‖ ≤ 1/4096 → ‖H z‖ ≤ 6)
    (hr : ∀ s, Small s → (H s).re = L s) (ha : Expands L J) :
    |J.q| ≤ 2^51 ∧ |J.u| ≤ 2^51 ∧ |J.v| ≤ 2^51 ∧
      ∀ s, Small s → |remainder L J s| ≤ 2^65*s^5 := by
  obtain ⟨h,hb',he⟩ := taylor hd hb
  obtain ⟨C,hC,hc⟩ := ha
  have hu (s : ℝ) (hs : Small s) :
      |h 0 + h 1*s + (h 2-J.q)*s^2 + (h 3-J.u)*s^3 + (h 4-J.v)*s^4| ≤ (C+2^65)*s^5 := by
    have hh := he s hs
    rw [hr s hs] at hh
    have hh' := hc s hs
    rw [remainder, Jet.eval] at hh'
    rw [abs_le] at hh hh' ⊢
    constructor <;> linarith
  obtain ⟨hq,hu',hv,h₀,h₁⟩ := unique_five (by positivity) hu
  rw [sub_eq_zero] at hq hu' hv
  refine ⟨by rw [← hq]; linarith [hb' 2],by rw [← hu']; linarith [hb' 3],
    by rw [← hv]; linarith [hb' 4],fun s hs => ?_⟩
  simpa only [hr s hs,h₀,h₁,hq,hu',hv,zero_mul,zero_add,remainder,Jet.eval] using he s hs

/-- A quadratic bound removes the two lowest coefficients of the cut logarithm. -/
theorem cauchy_exists {H : ℂ → ℂ} {L : ℝ → ℝ}
    (hd : DifferentiableOn ℂ H (closedBall 0 (1/4096)))
    (hb : ∀ z, ‖z‖ ≤ 1/4096 → ‖H z‖ ≤ 6)
    (hr : ∀ s, Small s → (H s).re = L s)
    (hl : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Small s → |L s| ≤ C*s^2) : ∃ J, Expands L J := by
  obtain ⟨h,_,he⟩ := taylor hd hb
  obtain ⟨C,hC,hc⟩ := hl
  have hlow (s : ℝ) (hs : Small s) :
      |0*s^2+h 0*s^3+h 1*s^4| ≤ (C+2^65+|h 2|+|h 3|+|h 4|)*s^5 := by
    have hs₀ := hs.1
    have hs₁ : s ≤ 1 := by linarith [hs.2]
    have he' := he s hs
    rw [hr s hs] at he'
    have ht : |h 0+h 1*s| ≤ (C+2^65+|h 2|+|h 3|+|h 4|)*s^2 := by
      have hpow (n : ℕ) (hn : 2 ≤ n) : s^n ≤ s^2 := pow_le_pow_of_le_one hs₀.le hs₁ hn
      have h₂ := abs_le.mp (show |h 2*s^2| ≤ |h 2| * s^2 by rw [abs_mul,abs_pow,abs_of_pos hs₀])
      have h₃ := abs_le.mp (show |h 3*s^3| ≤ |h 3| * s^2 by
        rw [abs_mul,abs_pow,abs_of_pos hs₀]; exact mul_le_mul_of_nonneg_left (hpow 3 (by decide)) (abs_nonneg _))
      have h₄ := abs_le.mp (show |h 4*s^4| ≤ |h 4| * s^2 by
        rw [abs_mul,abs_pow,abs_of_pos hs₀]; exact mul_le_mul_of_nonneg_left (hpow 4 (by decide)) (abs_nonneg _))
      rw [abs_le] at he' ⊢
      constructor <;> linarith [abs_le.mp (hc s hs),hpow 5 (by decide)]
    rw [show 0*s^2+h 0*s^3+h 1*s^4 = (h 0+h 1*s)*s^3 by ring, abs_mul, abs_pow, abs_of_pos hs₀]
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ s^3)).trans (le_of_eq (by ring))
  obtain ⟨_,h₀,h₁⟩ := jet_unique (by positivity) hlow
  refine ⟨⟨h 2,h 3,h 4⟩,2^65,by positivity,fun s hs => ?_⟩
  simpa only [hr s hs,h₀,h₁,zero_mul,zero_add,remainder,Jet.eval] using he s hs

end StrictStability.Fold.Loss
