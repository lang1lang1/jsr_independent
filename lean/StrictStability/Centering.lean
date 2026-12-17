module

public import StrictStability.Direct
public import StrictStability.Fold

@[expose] public section

/-! Rational coordinates centered at the first pure tensor. -/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold.Centering

variable {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι)

def basis : Matrix ι ι ℝ := Matrix.of fun i j =>
  if j = o then 1 else (if i = j then 1 else 0) - (if i = o then 1 else 0)

def dual : Matrix ι ι ℝ := Matrix.of fun i j =>
  if i = o then (Fintype.card ι : ℝ)⁻¹ else (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹

theorem basis_sum (j : ι) : ∑ i, basis o i j = if j = o then (Fintype.card ι : ℝ) else 0 := by
  by_cases hj : j = o <;> simp [basis, hj, Finset.sum_sub_distrib]

theorem dual_basis : dual o * basis o = 1 := by
  have : Nonempty ι := ⟨o⟩
  have hc : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i = o
  · subst i
    simp only [dual, of_apply, ↓reduceIte, ← Finset.mul_sum, basis_sum]
    by_cases h : j = o <;> simp [h, Ne.symm, hc, eq_comm]
  simp only [dual, of_apply, hi, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ← Finset.mul_sum, basis_sum]
  by_cases h : j = o <;> simp [basis, h, hi, hc]

theorem basis_dual : basis o * dual o = 1 := mul_eq_one_comm.mp (dual_basis o)

omit [Fintype ι] in
theorem basis_rat : RationalEntries (basis o) := by
  intro i j
  refine ⟨if j = o then 1 else (if i = j then 1 else 0) - (if i = o then 1 else 0), ?_⟩
  simp [basis, apply_ite Rat.cast]

theorem dual_rat : RationalEntries (dual o) := by
  intro i j
  refine ⟨if i = o then (Fintype.card ι : ℚ)⁻¹ else (if i = j then 1 else 0) - (Fintype.card ι : ℚ)⁻¹, ?_⟩
  simp [dual, apply_ite Rat.cast]

def change (M : Matrix ι ι ℝ) := basis o * M * dual o

theorem change_one : change o 1 = 1 := by rw [change, mul_one, basis_dual]

theorem change_mul (M N : Matrix ι ι ℝ) : change o (M*N) = change o M * change o N := by
  simp only [change, mul_assoc]
  rw [← mul_assoc (dual o) (basis o), dual_basis, one_mul]

theorem change_rat {M : Matrix ι ι ℝ} (h : RationalEntries M) : RationalEntries (change o M) :=
  ((basis_rat o).mul h).mul (dual_rat o)

theorem change_word {α : Type} (A : α → Matrix ι ι ℝ) (w : List α) :
    wordProd (change o ∘ A) w = change o (wordProd A w) := by
  induction w with
  | nil => simp [change_one]
  | cons a w ih =>
    simp only [wordProd, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Function.comp_apply] at ih ⊢
    rw [ih, change_mul]

theorem change_corner (i j : ι) : change o (Matrix.single o o 1) i j = (Fintype.card ι : ℝ)⁻¹ := by
  rw [change, Matrix.mul_apply]
  rw [Finset.sum_eq_single o]
  · simp [Matrix.mul_apply, Matrix.single_apply, basis, dual]
  · intro k _ hk
    simp [Matrix.mul_apply, Ne.symm hk]
  · simp

omit [Fintype ι] in
theorem basis_abs (i j : ι) : |basis o i j| ≤ 1 := by
  simp only [basis, of_apply]; split_ifs <;> norm_num

theorem dual_abs (i j : ι) : |dual o i j| ≤ 1 := by
  have : Nonempty ι := ⟨o⟩
  have hc : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hi := inv_le_one_of_one_le₀ hc
  have hpos : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  simp only [dual, of_apply, abs_le]; split_ifs <;> constructor <;> linarith

omit [DecidableEq ι] in
private theorem entry_mul {M N : Matrix ι ι ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hm : ∀ i j, |M i j| ≤ a) (hn : ∀ i j, |N i j| ≤ b) (i j : ι) :
    |(M*N) i j| ≤ (Fintype.card ι : ℝ) * (a*b) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (k : ι) : |M i k * N k j| ≤ a*b := by
    rw [abs_mul]; exact mul_le_mul (hm _ _) (hn _ _) (abs_nonneg _) ha
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hh k)

theorem positive {M : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hs : (Fintype.card ι : ℝ)^2 * ε < (Fintype.card ι : ℝ)⁻¹)
    (hm : ∀ i j, |(M - (Matrix.single o o 1 : Matrix ι ι ℝ)) i j| ≤ ε) (i j : ι) : 0 < change o M i j := by
  have h := entry_mul (a := 1) zero_le_one (basis_abs o)
    (entry_mul hε hm (dual_abs o)) i j
  rw [← mul_assoc, mul_sub, sub_mul, Matrix.sub_apply, one_mul, mul_one] at h
  change |change o M i j - change o (Matrix.single o o 1) i j| ≤ _ at h
  rw [change_corner] at h
  linarith [(abs_le.mp h).1]

end StrictStability.Fold.Centering
