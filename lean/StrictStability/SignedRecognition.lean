module

public import StrictStability.SignedBounds
public import StrictStability.FoldExpansion
public import StrictStability.FoldingRadius
public import StrictStability.StructuralReader

@[expose] public section

/-! Recognition, strict Schur stability and unit joint radius for the signed pair. -/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold.Signed

private theorem lower_amplitude {r : ℚ} (hr : ‖(r:ℂ)‖ ≤ 1/2^100) (x : Signs)
    {c : ℝ} (he : ∀ i n, c ≤ weight minus ((r:ℂ)^2) 4 x i n) (i : ℤ) (n : ℕ) :
    Real.sqrt c / distortion ≤ ‖wordProd (realPair r) (block x i n)‖ := by
  rw [div_le_iff₀' distortion_pos]
  have h := he (i-1) n
  rw [← raw_corner] at h
  have hh := (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,h⟩).trans (compare hr x (i-1) n).1
  simpa using hh

theorem extreme_iff {r : ℚ} (hr : ‖(r:ℂ)‖ ≤ 1/2^100) (x : Signs) :
    Extremal (realPair r) x ↔ Lower (weight minus ((r:ℂ)^2) 4) x := by
  constructor
  · rintro ⟨c,hc,he⟩
    have hd := distortion_pos
    have hp : 0 < 252 * distortion := by positivity
    refine ⟨(c/(252*distortion))^2,by positivity,fun a n => ?_⟩
    rw [← raw_corner]
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀' hp).mpr ((he _ _).trans (compare hr x a n).2)) 2
  · rintro ⟨c,hc,he⟩
    exact ⟨_,div_pos (Real.sqrt_pos.mpr hc) distortion_pos,lower_amplitude hr x he⟩

theorem common_lower {r : ℚ} (hr : ‖(r:ℂ)‖ ≤ 1/2^100) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Signs, Paperfolding x → ∀ i n,
      c ≤ ‖wordProd (realPair r) (block x i n)‖ := by
  have hs : ‖(r:ℂ)^2‖ ≤ 1/256 := by rw [norm_pow]; nlinarith [norm_nonneg (r:ℂ)]
  let b := Real.exp (-(2048 * ‖(r:ℂ)^2‖))
  have hb : 0 < b^4*b^2 := by unfold b; positivity
  exact ⟨_,div_pos (Real.sqrt_pos.mpr hb) distortion_pos,
    fun x hx => lower_amplitude hr x (uniform_lower 4 minus _ hs hx)⟩

theorem bounded {r : ℚ} (hr : ‖(r:ℂ)‖ ≤ 1/2^100) (h : LossEstimate (weight minus ((r:ℂ)^2) 4)) :
    ∃ C, 0 < C ∧ ProductBound (realPair r) C := by
  obtain ⟨ε,C,_,hC⟩ := h
  have hd := distortion_pos
  refine ⟨252 * distortion * Real.sqrt (Real.exp C), by positivity, fun w => ?_⟩
  let x : Signs := fun k => w[k.toNat]?.getD false
  have he : w = block x (-1+1) w.length := by
    conv => lhs; rw [← List.ofFn_get w]
    unfold block
    congr 1
    funext j
    simp [x, j.isLt]
  conv => lhs; rw [he]
  apply (compare hr x (-1) w.length).2.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.le_sqrt (norm_nonneg _) (Real.exp_pos _).le |>.mpr
  rw [raw_corner]
  have hm : 0 ≤ weight minus ((r:ℂ)^2) 4 x (-1) w.length := by rw [← raw_corner]; positivity
  rcases hm.eq_or_lt with hz|hp
  · rw [← hz]; exact (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp hp]
    simpa using hC x (-1) w.length ∅ (by simp)

def parameter (k : ℕ) : ℚ := 1/2^k

theorem parameter_bound {k : ℕ} (hk : 100 ≤ k) : ‖(parameter k:ℂ)‖ ≤ 1/2^100 := by
  simp only [parameter,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,norm_div,norm_pow,norm_one,Complex.norm_ofNat]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)

theorem parameter_small {k : ℕ} (hk : 100 ≤ k) : Loss.Small ((parameter k:ℝ)^2) := by
  have h := parameter_bound hk
  rw [← Complex.ofReal_ratCast,Complex.norm_real, Real.norm_eq_abs] at h
  refine ⟨by unfold parameter; positivity,?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  exact hh.trans (le_of_eq (by norm_num))

structure Properties (k : ℕ) : Prop where
  determinant : ∀ b, 0 < (rational (parameter k) b).det
  bounded : ∃ C, 0 < C ∧ ProductBound (realPair (parameter k)) C
  recurrent : ∀ x, Repeats x ∧ Extremal (realPair (parameter k)) x ↔ Paperfolding x
  uniform : ∃ c : ℝ, 0 < c ∧ ∀ x : Signs, Paperfolding x → ∀ i n,
    c ≤ ‖wordProd (realPair (parameter k)) (block x i n)‖
  radius : jsr (realPair (parameter k)) = 1
  schur : ∀ w : List Bool, w ≠ [] → StrictlySchur (wordProd (realPair (parameter k)) w)

theorem recognition {J : Loss.Jets} (h : Loss.Expansion false (Loss.losses minus 4) J)
    (k : ℕ) (hk : 100 ≤ k) : Properties k := by
  have hr := parameter_bound hk
  have hs := parameter_small hk
  have hl : LossEstimate (weight minus ((parameter k:ℂ)^2) 4) := by
    simpa only [Function.iterate_zero_apply, Complex.ofReal_pow,Complex.ofReal_ratCast]
      using Loss.loss_of_expansion h 0 _ hs
  have he (x : Signs) : Repeats x ∧ Extremal (realPair (parameter k)) x ↔ Paperfolding x := by
    rw [extreme_iff hr]
    simpa only [Complex.ofReal_pow,Complex.ofReal_ratCast] using Loss.characterization h _ hs x
  have hb := bounded hr hl
  obtain ⟨x,hx⟩ := exists_paperfolding
  obtain ⟨hj,hsch⟩ := folding_radius hb ⟨x,((he x).mpr hx).2⟩ (fun y hy hy' => (he y).mp ⟨hy,hy'⟩)
  exact ⟨fun b => by rw [det_rational]; unfold parameter; positivity,hb,he,common_lower hr,hj,hsch⟩

end StrictStability.Fold.Signed
