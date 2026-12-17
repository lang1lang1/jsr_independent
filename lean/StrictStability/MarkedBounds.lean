module

public import StrictStability.MarkedPair
public import StrictStability.Reduction

@[expose] public section

/-! Rational coefficients, a uniform product bound and the critical set of the binary pencil. -/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace StrictStability

variable {ι : Type*}

def RationalEntries (A : Matrix ι ι ℝ) : Prop := ∀ i j, ∃ q : ℚ, (q : ℝ) = A i j

theorem RationalEntries.one [DecidableEq ι] : RationalEntries (1 : Matrix ι ι ℝ) := by
  intro i j
  by_cases h : i = j
  · exact ⟨1, by simp [Matrix.one_apply, h]⟩
  · exact ⟨0, by simp [h]⟩

theorem RationalEntries.mul [Fintype ι] {A B : Matrix ι ι ℝ} (ha : RationalEntries A)
    (hb : RationalEntries B) : RationalEntries (A * B) := by
  choose a ha' using ha
  choose b hb' using hb
  intro i j
  exact ⟨∑ k, a i k * b k j, by simp [Matrix.mul_apply, ha', hb']⟩

theorem RationalEntries.tensor {κ : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (ha : RationalEntries A) (hb : RationalEntries B) : RationalEntries (A ⊗ₖ B) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨a, ha'⟩ := ha i j
  obtain ⟨b, hb'⟩ := hb k l
  exact ⟨a * b, by simp [ha', hb']⟩

theorem RationalEntries.sub {A B : Matrix ι ι ℝ} (ha : RationalEntries A)
    (hb : RationalEntries B) : RationalEntries (A - B) := by
  intro i j
  obtain ⟨a, ha'⟩ := ha i j
  obtain ⟨b, hb'⟩ := hb i j
  exact ⟨a - b, by simp [ha', hb']⟩

namespace Clock
set_option maxHeartbeats 1500000 in
theorem rational (t : ℚ) (bit : Bool) : RationalEntries (K t) ∧ RationalEntries (H bit t) := by
  have hk : RationalEntries (K t) := by
    let A : Matrix (Fin 5) (Fin 5) ℚ :=
      !![1-t, 0, 0, 2/3-t, (1-2*t)/3; 0, 1, t, 0, 0; 0, 0, 1-t, 0, 0;
         0, 0, 0, 1/3, 1/3; 0, 0, 0, 0, (1-t)/3]
    intro i j
    refine ⟨A i j, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [A, K]
  have hl : RationalEntries (L t) := by
    let A : Matrix (Fin 5) (Fin 5) ℚ :=
      !![1+t, 0, 0, 1/4+t, (1+t)/4; 0, 1/2, 0, 0, 0; 0, 0, (1+t)/2, 0, 0;
         0, 0, 0, 3/4, 0; 0, 0, 0, 0, 3*(1+t)/4]
    intro i j
    refine ⟨A i j, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [A, L]
  have hu : RationalEntries U := by
    let A : Matrix (Fin 5) (Fin 5) ℚ := vecMulVec ![0,0,1,0,1] ![1,2,0,0,1]
    intro i j
    refine ⟨A i j, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [A, U, vecMulVec]
  exact ⟨hk, by cases bit; exact hl; exact hu.mul hl⟩
end Clock

namespace Marked
variable {k : ℕ} [DecidableEq ι] (D : Fin k → Matrix ι ι ℝ) (mark : Fin k → Bool)

theorem rational (hd : ∀ e, RationalEntries (D e)) (t : ℚ) (b : Bool) :
    RationalEntries (binary D mark t b) := by
  have hg : RationalEntries (G ι t) := RationalEntries.one.tensor (Clock.rational t false).1
  have hh (e : Fin k) : RationalEntries (H D mark t e) := (hd e).tensor (Clock.rational t (mark e)).2
  rintro ⟨p,i⟩ ⟨q,j⟩
  simp only [binary, PairCode.pair, Weighted.matrix, Matrix.of_apply]
  split
  · rcases q with q | (_ | _) <;> cases b <;> simp only [PairCode.step] <;> (try split_ifs) <;>
      first | exact RationalEntries.one _ _ | exact hg _ _ | exact hh _ _ _ | exact ⟨0, Rat.cast_zero⟩
  · exact ⟨0, Rat.cast_zero⟩

variable [Fintype ι] [Nonempty ι] [NeZero k]

private theorem affine_bound (W : ℝ → Clock.Mat) (h : Clock.Affine W) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1/2) : ‖W t‖ ≤ ‖W 0‖ + ‖W 1 - W 0‖ := by
  rw [h t]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

theorem binary_bounded {C : ℝ} (hc : 0 < C) (hd : ProductBound D C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ 1/2 → ProductBound (binary D mark t) B := by
  obtain ⟨R, hR, hr⟩ := returns_bound D mark hc hd
  let size := fun W : ℝ → Clock.Mat => ‖W 0‖ + ‖W 1 - W 0‖
  let d : ℝ := Fintype.card (ι × Fin 5)
  let L := fun i => d * (‖D i‖ * size (Clock.H (mark i)))
  let B := max 1 (max (d * (‖(1 : Matrix ι ι ℝ)‖ * size Clock.K))
    (Finset.univ.sup' Finset.univ_nonempty L))
  have hb : 1 ≤ B := le_max_left ..
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  let F : ℝ := Fintype.card (PairCode.State k × (ι × Fin 5)) * (B * R * B)
  refine ⟨max 1 F, le_max_left .., fun t ht hu w => ?_⟩
  have hg : ‖G ι t‖ ≤ B := (tensor_upper _ _).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (affine_bound Clock.K (Clock.affine false).1 ht hu) (norm_nonneg _)) hd0).trans
    ((le_max_left ..).trans (le_max_right ..)))
  have hh (i : Fin k) : ‖H D mark t i‖ ≤ B := (tensor_upper _ _).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (affine_bound _ (Clock.affine (mark i)).2 ht hu) (norm_nonneg _)) hd0).trans
    ((Finset.le_sup' L (Finset.mem_univ i)).trans ((le_max_right ..).trans (le_max_right ..))))
  exact (PairCode.bounded _ _ hb hg hh (zero_le_one.trans hR) (hr t ht hu) w).trans (le_max_right ..)

theorem binary_critical {C : ℝ} (hc : 0 < C) (hd : ProductBound D C) {S : ℕ → Prop}
    (hr : Reads D mark S) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    jsr (binary D mark t) ≤ 1 ∧ (jsr (binary D mark t) = 1 ↔
      t = 0 ∨ ∃ n : ℕ, 0 < n ∧ S n ∧ t = (1/2 : ℝ)^(4^n : ℕ)) := by
  obtain ⟨B, hb, hp⟩ := binary_bounded D mark hc hd
  obtain ⟨E, he, hep⟩ := uniform_bound D mark hc.le hd
  have h1 := jsr_le_one_of_bounded _ (zero_lt_one.trans_le hb) (hp t ht hu)
  have h2 := jsr_le_one_of_bounded _ (zero_lt_one.trans_le he) (hep t ht hu)
  refine ⟨h1, ?_⟩
  rw [← critical_set D mark hc hd hr ht hu]
  have heq {x : ℝ} (hx : x ≤ 1) : x = 1 ↔ ¬ x < 1 := ⟨fun h => h.not_lt, fun h => le_antisymm hx (le_of_not_gt h)⟩
  rw [heq h1, heq h2, stable_iff]

end Marked
end StrictStability
