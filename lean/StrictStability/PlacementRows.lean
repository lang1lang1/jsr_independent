module

public import StrictStability.PlacementMaster

@[expose] public section

/-! Explicit normalized displacements for blocks beginning at a multiple of four. -/

namespace StrictStability.Reader.Placement
open Fold
noncomputable section

variable {n : ℤ} {j k : ℕ}

def τ (j : ℕ) : ℤ := if j = 0 then 1 else -1

theorem τ_sq (j : ℕ) : τ j * τ j = 1 := by unfold τ; split <;> decide

theorem at_mid (hn : Aligned c (k+2) n) : signZ (x (n+2^k)) = signZ (σ k) := by
  have hs : Spot c k 0 (n+2^k) := by simpa [Spot,Aligned] using hn
  rw [x,read cc σ hs]; cases σ k <;> rfl

@[simp] theorem sig_even (j : ℕ) : signZ (σ (2*j)) = 1 := by simp [σ,signZ]
@[simp] theorem sig_odd (j : ℕ) : signZ (σ (2*j+1)) = τ j := by
  cases j with
  | zero => rfl
  | succ j => simp [σ,signZ,τ,show (2*(j+1)+1)%2 = 1 by omega]

theorem ratio_odd (hn : Aligned c (2*j+1+2) n) : ratioAt a (2*j+1) n = 1 := by
  have hl := hn.lower hc (show 2*j+1 ≤ 2*j+1+2 by omega)
  rw [ratioAt,ha.half,ha.inside_succ hc _ _ hl,at_mid hn,
    at_mid (hn.lower hc (show 2*j+2 ≤ 2*j+1+2 by omega)),sig_even,sig_odd]
  simp [τ]; split <;> simp_all

theorem ratio_even (hn : Aligned c (2*j+2) n) : ratioAt a (2*j) n * τ (j-1) = τ j := by
  rw [ratioAt,ha.half,at_mid hn,sig_even,mul_one]
  cases j with
  | zero => simp [inside,ha.sq,τ]
  | succ j =>
    rw [show 2*(j+1) = 2*j+1+1 by omega] at hn ⊢
    rw [ha.inside_succ hc _ _ (hn.lower hc (by omega)),at_mid (hn.lower hc (by omega)),sig_odd]
    simp [τ]; split <;> norm_num

theorem phase_zero (hn : Aligned c 2 n) : phase n = 0 := by
  change (4:ℤ) ∣ n - 1 at hn
  apply Fin.ext; change ((n-1)%4).toNat = 0; omega

theorem start (hn : Aligned c 1 n) : jump a (residual X) 0 n = 1 ∧ jump a (residual Y) 0 n = 0 ∧
    jump a (residual X) 0 (n+1) = 0 ∧ jump a (residual Y) 0 (n+1) = 1 := by
  change (2:ℤ) ∣ n-1 at hn
  have h : (choice n).1.1.val % 2 = 0 := by change ((n-1)%4).toNat % 2 = 0; omega
  have h' : (choice (n+1)).1.1.val % 2 ≠ 0 := by change ((n+1-1)%4).toNat % 2 ≠ 0; omega
  simp only [jump,residual,pow_zero,X_step,Y_step,deltaX,deltaY,h,h',↓reduceIte,a,signZ]
  split_ifs <;> norm_num <;> omega

theorem rows (hn : Aligned c (2*j+1) n) :
    jump a (residual X) (2*j) n = 2^j ∧ jump a (residual Y) (2*j) n = 0 ∧
    jump a (residual X) (2*j) (n+2^(2*j)) = 0 ∧
    jump a (residual Y) (2*j) (n+2^(2*j)) = 2^j * τ (j-1) := by
  induction j generalizing n with
  | zero => simpa [τ] using start hn
  | succ j ih =>
    rw [Nat.mul_succ] at hn ⊢
    have hl := hn.lower hc (Nat.le_succ _)
    obtain ⟨hx,hy,hx',hy'⟩ := ih (hn.lower hc (by omega))
    rw [ha.expand hc hX hl,ha.expand hc hY hl,ha.expand_second hc hX hl,ha.expand_second hc hY hl,
      ratio_odd hn,hx,hy,hx',hy',pow_succ]
    refine ⟨by ring,by ring,by ring,?_⟩
    rw [Nat.add_sub_cancel]
    linear_combination 2 * 2^j * ratio_even hl

theorem basis : Basis c a (residual X) (residual Y) := by
  intro j n hn
  obtain ⟨hx,hy,hu,hv⟩ := rows hn
  exact .inl ⟨by rw [hx],hy,hu,by rw [hv,mul_mul_mul_comm,τ_sq,mul_one]⟩

theorem diagonal_row (hn : Aligned c (2*j+2) n) :
    jump a (residual X) (2*j+1) n = 2^j ∧ jump a (residual Y) (2*j+1) n = 2^j * τ j := by
  obtain ⟨hx,hy,hx',hy'⟩ := rows (hn.lower hc (Nat.le_succ _))
  rw [ha.join,ha.join,hx,hy,hx',hy',mul_zero,add_zero,zero_add,mul_left_comm,ratio_even hn]
  exact ⟨rfl,rfl⟩

end
end StrictStability.Reader.Placement

