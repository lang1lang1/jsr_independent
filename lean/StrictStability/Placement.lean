module

public import StrictStability.PlacementTests

@[expose] public section

/-! Placement of all reference tracks at the clock of offset one third. -/

namespace StrictStability.Reader
namespace Placement
noncomputable section
variable {n : ℤ} {j : ℕ}

theorem phase_one (h : phase n = 1) : x n = true := by
  have he := congrArg Fin.val h
  change ((n-1)%4).toNat = 1 at he
  have hs : Spot c 0 0 n := by change (4:ℤ) ∣ n-(1+1*(2*0+1)); omega
  rw [x,read cc σ hs]; rfl

theorem phase_three (h : phase n = 3) : x n = false := by
  have he := congrArg Fin.val h
  change ((n-1)%4).toNat = 3 at he
  have hs : Spot c 0 1 n := by change (4:ℤ) ∣ n-(1+1*(2*1+1)); omega
  rw [x,read cc σ hs]; rfl

theorem diag_phase (h : Aligned c (2*j+1) n) :
    phase n ≠ 1 ∧ phase n ≠ 3 ∧ (phase n = 2 → j = 0) := by
  have hd : (2:ℤ) ∣ n - 1 := h.lower hc (show 1 ≤ 2*j+1 by omega)
  have he : (phase n).val = ((n-1)%4).toNat := rfl
  refine ⟨fun h => ?_,fun h => ?_,fun h2 => ?_⟩
  · rw [h] at he; change 1 = _ at he; omega
  · rw [h] at he; change 3 = _ at he; omega
  · by_contra hn
    have hz := phase_zero (h.lower hc (show 2 ≤ 2*j+1 by omega))
    rw [hz] at h2; contradiction

theorem layer (h : layerAt third n = some j) (k : ℕ) : k ≤ j ↔ Near A (X n) k ∧ Near B (Y n) k := by
  rw [← align_iff,Aligned,c_even,pow_mul,show (2:ℤ)^2 = 4 by decide]
  exact third_compatible.layer_iff h k

end
end Placement

open Placement in
theorem reference_path : ReferencePath := by
  refine ⟨path,path_ok,samples,X_step,Y_step,fun n j hj => ?_⟩
  obtain ⟨hx,hy⟩ := (layer hj j).mp le_rfl
  by_cases hX : Near A (X n) (j+1)
  · have hY : ¬ Near B (Y n) (j+1) := fun h => Nat.not_succ_le_self _ ((layer hj _).mpr ⟨hX,h⟩)
    obtain ⟨u,hu⟩ := get_spot cb hy hY
    have hb := vertical hu hX
    refine ⟨fun h => ?_,fun _ => hb,.inr (.inl ⟨hb,atY hu⟩)⟩
    exact Bool.noConfusion ((phase_one h).symm.trans hb.1)
  obtain ⟨t,ht⟩ := get_spot ca hx hX
  by_cases hY : Near B (Y n) (j+1)
  · have ha := horizontal ht hY
    refine ⟨fun _ => ha,fun h => ?_,.inl ⟨ha,atX ht,neighbor ht hY,child ht hY⟩⟩
    exact Bool.noConfusion ((phase_three h).symm.trans ha.1)
  obtain ⟨u,hu⟩ := get_spot cb hy hY
  obtain ⟨h1,h3,h2⟩ := diag_phase (diag_time ht hu).1
  obtain ⟨hd,hf⟩ := diagonal ht hu
  exact ⟨fun h => (h1 h).elim,fun h => (h3 h).elim,.inr (.inr ⟨hd,atX ht,atY hu,hf,h2⟩)⟩

end StrictStability.Reader
