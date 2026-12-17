module

public import StrictStability.Witness

@[expose] public section

/-! Deterministic matrix-weighted paths and their block matrices. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entry_norm_le (M : Matrix ι ι ℝ) (i j : ι) : ‖M i j‖ ≤ ‖M‖ := by
  let x : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have hx : ‖x‖ = 1 := by simp [x]
  have he : x.ofLp = Pi.single j 1 := PiLp.ofLp_single 2 j 1
  have ht := M.l2_opNorm_mulVec x
  rw [hx, mul_one, he, Matrix.mulVec_single_one] at ht
  exact (PiLp.norm_apply_le _ i).trans ht

theorem opNorm_le_card (M : Matrix ι ι ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i j, ‖M i j‖ ≤ B) : ‖M‖ ≤ Fintype.card ι * B := by
  have hn : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hs : ‖M‖ ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
    rw [← Real.le_sqrt (norm_nonneg _) hn, ← l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_mul]
    refine sum_le_sum fun i _ => ?_
    change ‖(M *ᵥ x.ofLp) i‖ ^ 2 ≤ _
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    exact sum_mul_sq_le_sq_mul_sq univ (M i) x.ofLp
  apply le_of_sq_le_sq _ (by positivity)
  apply hs.trans
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, B ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simpa using pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = _ := by simp; ring

namespace Weighted

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

abbrev Arrow (Q ι : Type*) := Q → Q × Matrix ι ι ℝ

def matrix (f : Arrow Q ι) : Matrix (Q × ι) (Q × ι) ℝ :=
  Matrix.of fun p q => if p.1 = (f q.1).1 then (f q.1).2 p.2 q.2 else 0

def comp (g f : Arrow Q ι) : Arrow Q ι := fun q =>
  ((g (f q).1).1, (g (f q).1).2 * (f q).2)

omit [DecidableEq ι] in
theorem matrix_comp (g f : Arrow Q ι) : matrix (comp g f) = matrix g * matrix f := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [matrix, comp, Matrix.mul_apply, ite_mul, mul_ite]

variable (f : α → Arrow Q ι)

def run : List α → Arrow Q ι
  | [] => fun p => (p, 1)
  | a :: w => comp (run w) (f a)

omit [Fintype Q] [DecidableEq Q] in
theorem run_append (u v : List α) (p : Q) :
    run f (u ++ v) p = ((run f v (run f u p).1).1, (run f v (run f u p).1).2 * (run f u p).2) := by
  induction u generalizing p with
  | nil => simp [run]
  | cons a u ih => simp [run, comp, ih, Matrix.mul_assoc]

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem run_singleton (a : α) (p : Q) : run f [a] p = f a p := by
  simp [run, comp]

theorem word_matrix (w : List α) : wordProd (fun a => matrix (f a)) w = matrix (run f w) := by
  induction w with
  | nil =>
    ext ⟨p,i⟩ ⟨q,j⟩
    simp [matrix, run, Matrix.one_apply, Prod.mk.injEq, ite_and]
    split_ifs <;> simp_all
  | cons a w ih =>
    rw [run, matrix_comp, ← ih]
    simp [wordProd]

theorem norm_weight_le (g : Arrow Q ι) (p : Q) : ‖(g p).2‖ ≤ Fintype.card ι * ‖matrix g‖ := by
  apply opNorm_le_card _ (norm_nonneg _)
  intro i j
  simpa [matrix] using entry_norm_le (matrix g) ((g p).1,i) (p,j)

theorem norm_matrix_le (g : Arrow Q ι) {B : ℝ} (hb : 0 ≤ B) (h : ∀ p, ‖(g p).2‖ ≤ B) :
    ‖matrix g‖ ≤ Fintype.card (Q × ι) * B := by
  apply opNorm_le_card _ hb
  rintro ⟨p,i⟩ ⟨q,j⟩
  simp only [matrix, Matrix.of_apply]
  split
  · exact (entry_norm_le _ _ _).trans (h q)
  · simpa using hb

end Weighted
end StrictStability
