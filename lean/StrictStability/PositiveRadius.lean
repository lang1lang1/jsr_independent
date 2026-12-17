module

public import StrictStability.FoldingRadius
public import StrictStability.PositiveRecognition
public import StrictStability.StructuralReader

@[expose] public section

noncomputable section
open scoped Matrix.Norms.L2Operator
namespace StrictStability.Fold.Positive
open Herm

/-- Properties of the positive representation at one dyadic scale. -/
structure Family (r : ℝ) : Prop where
  rational : ∀ x, RationalEntries (pair r x)
  positive : ∀ x i j, 0 < pair r x i j
  determinant : ∀ x, (pair r x).det = r^8652 ∧ 0 < (pair r x).det
  bounded : ∃ C, 0 < C ∧ ProductBound (pair r) C
  characterization : ∀ x, Repeats x ∧ Extremal (pair r) x ↔ Paperfolding x
  uniform : ∃ c : ℝ, 0 < c ∧ ∀ x : Signs, Paperfolding x → ∀ i n,
    c ≤ ‖wordProd (pair r) (block x i n)‖
  radius : jsr (pair r) = 1
  schur : ∀ w : List Bool, w ≠ [] → StrictlySchur (wordProd (pair r) w)

theorem family {J : Loss.Jets} (h : Loss.Expansion true (Loss.losses plus 3) J)
    (k : ℕ) (hk : 100 ≤ k) : Family (1/2^k) := by
  let r : ℝ := 1/2^k
  have hp : 0 < r := by unfold r; positivity
  have hr : ‖r‖ ≤ 1/2^100 := by
    rw [Real.norm_eq_abs,abs_of_pos hp]
    unfold r; gcongr; norm_num
  have hs : Loss.Small (r^2) := by
    rw [Real.norm_eq_abs,abs_of_pos hp] at hr
    exact ⟨by positivity, by nlinarith⟩
  have hl := Loss.loss_of_expansion h 0 _ hs
  have hb := bounded hr (by simpa [mass] using hl)
  have he (x : Signs) : Repeats x ∧ Extremal (pair r) x ↔ Paperfolding x := by
    rw [extreme_iff hr x,mass]
    simpa only [Complex.ofReal_pow] using Loss.characterization h _ hs x
  obtain ⟨x,hx⟩ := exists_paperfolding
  obtain ⟨hradius,hschur⟩ := folding_radius hb ⟨x,complete hr x hx⟩ (fun y hy hy' => (he y).mp ⟨hy,hy'⟩)
  refine ⟨fun x => ?_,positive hr,fun x => ⟨det_pair r x,?_⟩,hb,he,?_,hradius,hschur⟩
  · simpa using rational (1/2^k) x
  · rw [det_pair]; positivity
  · have hq : ‖(r : ℂ)^2‖ ≤ 1/256 := by rw [norm_pow, Complex.norm_real]; nlinarith [norm_nonneg r]
    let u := Real.exp (-(2048 * ‖(r : ℂ)^2‖))
    refine ⟨(u^3*u^2)/distortion,div_pos (by unfold u; positivity) distortion_pos,
      fun y hy i n => (div_le_iff₀' distortion_pos).mpr ?_⟩
    simpa only [sub_add_cancel] using (uniform_lower 3 plus _ hq hy (i-1) n).trans (compare hr y (i-1) n).1

end StrictStability.Fold.Positive
