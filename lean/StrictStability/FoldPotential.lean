module

public import StrictStability.Assembly

@[expose] public section

/-! Upper bounds for the logarithmic growth of disjoint blocks. -/

open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Bool → Matrix ι ι ℝ)

def penalty (D : ℝ) (w : List Bool) : ℝ := min 0 (Real.log (D * ‖wordProd A w‖))

/-- The tail absorbs blocks whose contribution is truncated to zero. -/
theorem penalty_bound {D : ℝ} (hd : 1 ≤ D) (hb : ProductBound A D)
    (hne : ∀ w, wordProd A w ≠ 0) (x : Signs) (n m : ℕ) :
    Real.log ‖wordProd A (block x 0 (n*m))‖ ≤ Real.log D +
      ∑ j ∈ Finset.range m, penalty A D (block x (↑(n*j : ℕ)) n) := by
  have hp (w) : 0 < ‖wordProd A w‖ := norm_pos_iff.mpr (hne w)
  have hD : 0 < D := zero_lt_one.trans_le hd
  suffices h : ∀ v, Real.log ‖wordProd A (block x 0 (n*m) ++ v)‖ ≤ Real.log D +
      ∑ j ∈ Finset.range m, penalty A D (block x (↑(n*j : ℕ)) n) by simpa using h []
  induction m with
  | zero =>
    intro v
    rw [Finset.sum_range_zero, add_zero]
    exact Real.log_le_log (hp _) (hb _)
  | succ m ih =>
    intro v
    rw [Nat.mul_succ, block_add, zero_add, Finset.sum_range_succ, ← add_assoc, penalty,
      add_min, add_zero]
    apply le_min
    · rw [List.append_assoc]
      exact ih _
    let u := block x 0 (n*m)
    let w := block x (↑(n*m : ℕ)) n
    have hmul : ‖wordProd A (u ++ w ++ v)‖ ≤ ‖wordProd A u‖ * (D * ‖wordProd A w‖) := by
      rw [List.append_assoc, wordProd_append, wordProd_append, mul_comm ‖wordProd A u‖]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb v) (hp w).le)) (hp u).le)
    have hu : Real.log ‖wordProd A u‖ ≤ Real.log D +
        ∑ j ∈ Finset.range m, penalty A D (block x (↑(n*j : ℕ)) n) := by simpa [u] using ih []
    have hl := Real.log_le_log (hp _) hmul
    rw [Real.log_mul (hp u).ne' (mul_pos hD (hp w)).ne'] at hl
    exact hl.trans (add_le_add_left hu _)

theorem word_ne_zero_of_det [Nonempty ι] (h : ∀ b, 0 < (A b).det) : ∀ w, wordProd A w ≠ 0 := by
  have hd (w : List Bool) : 0 < (wordProd A w).det := by
    induction w with
    | nil => simp [wordProd]
    | cons b w ih =>
      rw [show b :: w = [b] ++ w by rfl, wordProd_append, Matrix.det_mul]
      exact mul_pos ih (by simpa [wordProd] using h b)
  intro w hw
  have hp := hd w
  simp [hw] at hp

end StrictStability.Fold
