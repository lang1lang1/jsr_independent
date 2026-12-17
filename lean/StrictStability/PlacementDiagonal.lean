module

public import StrictStability.PlacementAxis

@[expose] public section

/-! The two odd parts on the diagonal determine the master sign. -/

namespace StrictStability.Reader.Placement
noncomputable section

variable {n m t u : ℤ} {j k : ℕ}

theorem sum_iff (hm : Aligned c (2*j) m) :
    (2:ℤ)^(j+1) ∣ (X m-A (j+1)) + (Y m-B (j+1)) ↔ Aligned c (2*j+1) m := by
  let r := c (2*j+2)
  have hr : Aligned c (2*j+2) r := by simp [r,Aligned]
  change (2:ℤ)^(j+1) ∣ (X m-X r)+(Y m-Y r) ↔ _
  have hl := hr.lower hc (Nat.le_succ _)
  constructor
  · exact fun h => Near.move (a := c) (u := r) hl (axis_even ha hc basis (hl.lower hc (Nat.le_succ _)) hm h)
  · exact fun h => by_contra fun hn => non_diagonal ha hc basis hm hr hn h

theorem mid_iff (hm : Aligned c (k+1) m) :
    signZ (x (m+2^k)) = signZ (σ k) ↔ Aligned c (k+2) m := by
  refine ⟨fun h => ?_,at_mid⟩
  by_contra hn
  have hr := prev_grid hc hm hn
  have he := hc.midpoint (hr.lower hc (Nat.le_succ _))
  rw [sub_add_cancel,h,at_mid hr] at he
  exact (by decide : ∀ b, signZ b ≠ -signZ b) _ he

theorem jump_delta {F : ℤ → ℤ} {d : ℤ} (h : jump a (residual F) k m = d) :
    F (m+2^k) - F m = d * a m + 2*2^k := by
  rw [← h,jump,mul_assoc,ha.sq,mul_one,residual,residual]; ring

theorem diagonal_sign (hm : Aligned c (2*j+2) m)
    (hx : Spot A j t (X (m+2^(2*j+1)))) (hy : Spot B j u (Y (m+2^(2*j+1)))) :
    x (m+2^(2*j+1)) = mulSign (χ t) (χ u) := by
  obtain ⟨hx',hy'⟩ := diagonal_row hm
  have hd := mul_dvd_mul (pow_dvd_pow (2:ℤ) (show j ≤ 2*j+1 by omega)) (dvd_refl (4:ℤ))
  have hd' : (2:ℤ)^(j+2) ∣ 4 * 2^(2*j+1) := by
    rw [pow_add,show (2:ℤ)^2 = 4 by decide,mul_comm 4]; exact hd
  let z := 2*t+1+(2*u+1) - (1+τ j)*a m
  have hdiv : (2:ℤ)^(j+2) ∣ ((X m-A (j+2))+(Y m-B (j+2))) - 2^j*z := by
    convert dvd_sub (dvd_add hx hy) hd' using 1
    unfold z; linear_combination -(jump_delta hx') - (jump_delta hy')
  have he : signZ (x (m+2^(2*j+1))) = τ j ↔ 4 ∣ z := by
    rw [← sig_odd,mid_iff hm,show 2*j+1+2 = 2*(j+1)+1 by omega,← sum_iff (j := j+1) hm]
    have hz : (2:ℤ)^(j+2) ∣ 2^j*z ↔ 4 ∣ z := by
      rw [pow_add,show (2:ℤ)^2 = 4 by decide,mul_dvd_mul_iff_left (by positivity)]
    rw [← hz]
    exact ⟨fun h => by simpa using dvd_sub h hdiv,fun h => by simpa using dvd_add hdiv h⟩
  have hs : a m = 1 ∨ a m = -1 := sq_eq_one_iff.mp (by rw [pow_two,ha.sq])
  have ht : τ j = 1 ∨ τ j = -1 := sq_eq_one_iff.mp (by rw [pow_two,τ_sq])
  apply Bool.eq_iff_iff.mpr
  unfold z at he
  rcases hs with hs|hs <;> rcases ht with ht|ht <;> rw [hs,ht] at he <;>
    cases hb : x (m+2^(2*j+1)) <;> rw [hb] at he <;> simp [signZ,χ,mulSign] at he ⊢ <;> omega

end
end StrictStability.Reader.Placement


