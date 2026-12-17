module

public import StrictStability.Positive
public import StrictStability.Direct

@[expose] public section

/-! Quantitative bounds for the cubic and Hermitian tensor factors. -/

open Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold.Positive
open Herm

abbrev Index := Fin 21 × Fin 21

private theorem mul_estimate {A B : Matrix Index Index ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Index) :
    ‖(A*B) i j‖ ≤ 441 * (a*b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (k : Index) : ‖A i k * B k j‖ ≤ a*b := by
    rw [norm_mul]; exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) ha
  simpa [Index, Fintype.card_prod] using Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)

theorem herm_bound {A : Matrix Index Index ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, ‖A i j‖ ≤ b) (i j : Index) :
    ‖(dual * (A * basis) : Matrix Index Index ℂ) i j‖ ≤ 972405*b := by
  refine (mul_estimate zero_le_one dual_bound (mul_estimate hb h basis_bound) i j).trans ?_
  linarith

theorem action_bound {M : Square 21 ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, ‖M i j‖ ≤ b)
    (i j : Index) : ‖action M i j‖ ≤ 972405*b^2 := by
  rw [← Complex.norm_real, real_action]
  apply herm_bound (sq_nonneg _)
  rintro ⟨i,j⟩ ⟨k,l⟩
  change ‖M i k * conj (M j l)‖ ≤ _
  rw [norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul (h _ _) (h _ _) (norm_nonneg _) hb

theorem raw_norm {r : ℝ} (hr : ‖r‖ ≤ 1/2^100) (x : Signs) (a : ℤ) (n : ℕ) :
    ‖wordProd (raw r) (block x (a+1) n)‖ ≤ 5145967260 * mass r x a n := by
  rw [raw_word, mass, weight, basic_read]
  have hc : ‖(r : ℂ)‖ ≤ 1/2^100 := by rwa [Complex.norm_real]
  have h := cube_bound (norm_nonneg _) ((Form.basic : Form ℝ).Tprod_max hr x a n)
  have g := action_bound (norm_nonneg _) (plus.Tprod_max hc x a n)
  refine (opNorm_le_card _ (mul_nonneg (by positivity : 0 ≤ 3*‖read .basic (r^2) x a n‖^3)
    (by positivity : 0 ≤ 972405*‖read plus ((r : ℂ)^2) x a n‖^2)) ?_).trans ?_
  · rintro ⟨i,k⟩ ⟨j,l⟩
    rw [kroneckerMap_apply, norm_mul]
    exact mul_le_mul (h i j) (g k l) (norm_nonneg _) (by positivity)
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)

end StrictStability.Fold.Positive
