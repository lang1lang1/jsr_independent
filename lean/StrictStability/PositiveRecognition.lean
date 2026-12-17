module

public import StrictStability.PositiveEntries
public import StrictStability.FoldExpansion

@[expose] public section

/-! The order-1764 representation and its extremal words. -/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold.Positive
open Herm Centering

def distortion : ℝ := 1 + ‖Centering.basis (0 : Space)‖ * ‖Centering.dual (0 : Space)‖

theorem distortion_pos : 0 < distortion := by unfold distortion; positivity

theorem compare {r : ℝ} (hr : ‖r‖ ≤ 1/2^100) (x : Signs) (a : ℤ) (n : ℕ) :
    mass r x a n ≤ distortion * ‖wordProd (pair r) (block x (a+1) n)‖ ∧
    ‖wordProd (pair r) (block x (a+1) n)‖ ≤ (distortion * 5145967260) * mass r x a n := by
  have h := StrictStability.change_norm (raw r) (pair r) _ _ (Centering.basis_dual 0)
    (Centering.dual_basis 0) (fun _ => rfl) (block x (a+1) n)
  have h' := StrictStability.change_norm (pair r) (raw r) _ _ (Centering.dual_basis 0)
    (Centering.basis_dual 0) (fun b => by
      simp only [pair, Function.comp_apply, Centering.change, Matrix.mul_assoc]
      rw [Centering.dual_basis, Matrix.mul_one, ← Matrix.mul_assoc, Centering.dual_basis, Matrix.one_mul])
    (block x (a+1) n)
  constructor
  · rw [← raw_corner]
    refine (entry_norm_le _ _ _).trans (h'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    rw [distortion, mul_comm]; exact le_add_of_nonneg_left zero_le_one
  · rw [mul_assoc]
    exact h.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) (raw_norm hr x a n)
      (norm_nonneg _) distortion_pos.le)

theorem extreme_iff {r : ℝ} (hr : ‖r‖ ≤ 1/2^100) (x : Signs) :
    Extremal (pair r) x ↔ Lower (mass r) x := by
  constructor
  · rintro ⟨c,hc,he⟩
    have hp := mul_pos distortion_pos (by norm_num : (0:ℝ) < 5145967260)
    exact ⟨_,div_pos hc hp,fun i n => (div_le_iff₀' hp).mpr ((he _ _).trans (compare hr x i n).2)⟩
  · rintro ⟨c,hc,he⟩
    refine ⟨_,div_pos hc distortion_pos, fun i n => (div_le_iff₀' distortion_pos).mpr ?_⟩
    simpa using (he _ _).trans (compare hr x (i-1) n).1

theorem complete {r : ℝ} (hr : ‖r‖ ≤ 1/2^100) (x : Signs) (hx : Paperfolding x) :
    Extremal (pair r) x := by
  have hs : ‖(r : ℂ)^2‖ ≤ 1/256 := by rw [norm_pow, Complex.norm_real]; nlinarith [norm_nonneg r]
  exact (extreme_iff hr x).mpr ⟨_, by positivity, uniform_lower 3 plus _ hs hx⟩

theorem bounded {r : ℝ} (hr : ‖r‖ ≤ 1/2^100) (h : LossEstimate (mass r)) :
    ∃ C, 0 < C ∧ ProductBound (pair r) C := by
  obtain ⟨ε,C,_,hC⟩ := h
  have hd := distortion_pos
  refine ⟨distortion * 5145967260 * Real.exp C, by positivity, fun w => ?_⟩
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
  have hm : 0 ≤ mass r x (-1) w.length := by rw [← raw_corner]; positivity
  rcases hm.eq_or_lt with hz|hp
  · rw [← hz]; exact (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp hp]
    simpa using hC x (-1) w.length ∅ (by simp)

theorem recognition (r : ℚ) (hr : ‖(r : ℝ)‖ ≤ 1/2^100)
    (h : ∀ j : ℕ, LossEstimate (weight (Form.bar^[j] plus) ((((r : ℝ) : ℂ)^2)^(2^j : ℕ)) 3))
    : Recognizes (pair r) Paperfolding := by
  have h₀ : LossEstimate (mass r) := by simpa [mass] using h 0
  refine ⟨rational r, fun x i j => (positive hr x i j).le, bounded hr h₀, ?_, complete hr⟩
  intro x hx he
  exact paperfolding_of_loss 3 plus _ h hx.recurrent ((extreme_iff hr x).mp he)

theorem representation {J : Loss.Jets} (h : Loss.Expansion true (Loss.losses plus 3) J) :
    FoldingRepresentation := by
  let r : ℚ := 1/2^100
  have hr : ‖(r : ℝ)‖ ≤ 1/2^100 := by norm_num [r]
  have hs : Loss.Small ((r : ℝ)^2) := by norm_num [Loss.Small, r]
  have hscale (j : ℕ) : Loss.Small (((r : ℝ)^2)^(2^j : ℕ)) := by
    induction j with
    | zero => simpa using hs
    | succ j ih => rw [pow_succ 2 j, pow_mul]; exact ih.sq
  have hp := recognition r hr (fun j => by
    simpa only [Complex.ofReal_pow] using Loss.loss_of_expansion h j _ (hscale j))
  let e : Fin 1764 ≃ Space := (Fintype.equivFinOfCardEq (by simp [Space])).symm
  exact ⟨_,hp.renumber e⟩

end StrictStability.Fold.Positive
