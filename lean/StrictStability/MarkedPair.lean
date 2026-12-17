module

public import StrictStability.Marked

@[expose] public section

/-! The common change of basis, followed by the binary return code. -/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace StrictStability

variable {α ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A fixed multiplicative norm comparison preserves uniform decay. -/
theorem stable_of_dominated [Fintype α] [Nonempty α]
    (A : α → Matrix ι ι ℝ) (B : α → Matrix κ κ ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ w, ‖wordProd B w‖ ≤ C * ‖wordProd A w‖) (ha : jsr A < 1) : jsr B < 1 := by
  apply (stable_iff_tail B).mpr
  intro ε hε
  obtain ⟨N, hn⟩ := (stable_iff_tail A).mp ha (ε / (C+1)) (by positivity)
  refine ⟨N, fun w hw => (hd w).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
    ((le_div_iff₀' (by positivity)).mp (hn _ hw))

theorem change_word (A B : α → Matrix ι ι ℝ) (U V : Matrix ι ι ℝ)
    (hu : U * V = 1) (hv : V * U = 1) (h : ∀ i, B i = U * A i * V) (w : List α) :
    wordProd B w = U * wordProd A w * V := by
  induction w with
  | nil => simp [hu]
  | cons a w ih =>
    have step (X : α → Matrix ι ι ℝ) : wordProd X (a::w) = wordProd X w * X a := by simp [wordProd]
    rw [step, step, ih, h, Matrix.mul_assoc, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hv]
    simp [Matrix.mul_assoc]

theorem change_norm (A B : α → Matrix ι ι ℝ) (U V : Matrix ι ι ℝ)
    (hu : U * V = 1) (hv : V * U = 1) (h : ∀ i, B i = U * A i * V) (w : List α) :
    ‖wordProd B w‖ ≤ ‖U‖ * ‖V‖ * ‖wordProd A w‖ := by
  rw [change_word A B U V hu hv h, mul_right_comm ‖U‖]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

namespace Marked
variable {k : ℕ} (D : Fin k → Matrix ι ι ℝ) (mark : Fin k → Bool)

abbrev G (ι : Type*) [DecidableEq ι] (t : ℝ) := (1 : Matrix ι ι ℝ) ⊗ₖ Clock.K t
abbrev H (t : ℝ) (i : Fin k) := D i ⊗ₖ Clock.H (mark i) t

def binary (t : ℝ) := PairCode.pair (G ι t) (H D mark t)
def returns (t : ℝ) := PairCode.family (G ι t) (H D mark t)

abbrev basis (ι : Type*) [DecidableEq ι] (U : Clock.Mat) := (1 : Matrix ι ι ℝ) ⊗ₖ U

theorem cancel_basis (U V : Clock.Mat) (h : U * V = 1) : basis ι U * basis ι V = 1 := by
  rw [basis, basis, ← mul_kronecker_mul, h, one_mul, one_kronecker_one]

theorem returns_eq (t : ℝ) (i : Fin k) : returns D mark t i =
    basis ι Clock.S * edges D mark t i * basis ι Clock.T := by
  simp only [returns, PairCode.family, basis, edges, parallel, clock, Function.comp_apply, G, H,
    ← mul_kronecker_mul, one_mul, mul_one, Clock.factorization]

theorem returns_bound {C : ℝ} (hc : 0 < C) (hd : ProductBound D C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ 1/2 → ProductBound (returns D mark t) B := by
  obtain ⟨B, _, hb⟩ := uniform_bound D mark hc.le hd
  refine ⟨max 1 (‖basis ι Clock.S‖ * ‖basis ι Clock.T‖ * B), le_max_left .., fun t ht hu w => ?_⟩
  apply le_trans _ (le_max_right ..)
  exact (change_norm _ _ _ _ (cancel_basis _ _ Clock.change_basis.2)
    (cancel_basis _ _ Clock.change_basis.1) (returns_eq D mark t) w).trans
    (mul_le_mul_of_nonneg_left (hb t ht hu w) (by positivity))

variable [Nonempty ι] [NeZero k]

theorem stable_iff (t : ℝ) : jsr (binary D mark t) < 1 ↔ jsr (edges D mark t) < 1 := by
  rw [binary, PairCode.stable_iff]
  have hs := cancel_basis (ι := ι) _ _ Clock.change_basis.2
  have ht := cancel_basis (ι := ι) _ _ Clock.change_basis.1
  have he (i : Fin k) : edges D mark t i = basis ι Clock.T * returns D mark t i * basis ι Clock.S := by
    rw [returns_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, one_mul, Matrix.mul_assoc, ht, mul_one]
  exact ⟨stable_of_dominated _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (change_norm _ _ _ _ ht hs he),
    stable_of_dominated _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (change_norm _ _ _ _ hs ht (returns_eq D mark t))⟩

omit [Fintype ι] [Nonempty ι] [NeZero k] in
theorem nonnegative (hd : ∀ e i j, 0 ≤ D e i j) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    ∀ b i j, 0 ≤ binary D mark t b i j := by
  apply PairCode.nonnegative
  · rintro ⟨i,a⟩ ⟨j,b⟩
    exact mul_nonneg (show 0 ≤ (1 : Matrix ι ι ℝ) i j by simp [Matrix.one_apply]; split <;> simp)
      ((Clock.nonnegative ht hu false).1 a b)
  · rintro e ⟨i,a⟩ ⟨j,b⟩
    exact mul_nonneg (hd e i j) ((Clock.nonnegative ht hu (mark e)).2 a b)

omit [Fintype ι] [Nonempty ι] [NeZero k] in
theorem affine (t : ℝ) : binary D mark t true = binary D mark 0 true +
    t • (binary D mark 1 true - binary D mark 0 true) := by
  let F := fun s => G ι s
  let J := H D mark
  have hf : F t = F 0 + t • (F 1 - F 0) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [F, G, (Clock.affine false).1 t]
    ring
  have hj : J t = fun i => J 0 i + t • (J 1 i - J 0 i) := by
    funext i
    ext ⟨p,a⟩ ⟨q,b⟩
    simp [J, H, (Clock.affine (mark i)).2 t]
    ring
  have hh (s : ℝ) : PairCode.pair (F 0 + s • (F 1 - F 0)) (fun i => J 0 i + s • (J 1 i - J 0 i)) true =
      binary D mark 0 true + s • PairCode.pair (F 1 - F 0) (fun i => J 1 i - J 0 i) true :=
    PairCode.affine _ _ _ _ _
  have h1 := hh 1
  simp only [one_smul, add_sub_cancel] at h1
  have ht := hh t
  rw [← hf, ← hj] at ht
  change binary D mark 1 true = _ at h1
  rw [h1, add_sub_cancel_left]
  exact ht

end Marked
end StrictStability
