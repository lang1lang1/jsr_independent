module

public import StrictStability.PositiveBounds

@[expose] public section

/-! Strict positivity after the rational change of basis. -/

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Positive
open Herm

private theorem corner_basis :
    dual * ((Matrix.single 0 0 1 : Matrix Index Index ℂ) * basis) = Matrix.single 0 0 1 := by
  have h : (Matrix.single 0 0 1 : Matrix Index Index ℂ) * basis = Matrix.single 0 0 1 := by
    ext p q
    by_cases hp : p = 0
    · subst p; rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [basis, unit, Matrix.single_apply]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · simp [Matrix.mul_apply, Ne.symm hp]
  rw [h]
  ext ⟨i,j⟩ q
  rw [Herm.row]
  by_cases hij : i = j
  · simp [hij]
  · have h : (0 : Index) ≠ (i,j) := by intro e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; contradiction
    have h' : (0 : Index) ≠ (j,i) := by intro e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; contradiction
    simp [hij, h, h']

private theorem max_T {r : ℂ} (hr : ‖r‖ ≤ 1/2^100) (x : Bool) (i j : Fin 21) :
    ‖plus.T r (sign x) i j‖ ≤ 1 := by
  simpa [Form.Tprod, letters] using plus.Tprod_max hr (fun _ => x) 0 1 i j

private theorem T_corner (r : ℂ) (x : Bool) : plus.T r (sign x) 0 0 = 1 := by
  have h := plus.Tprod_entry r (sq_letters (fun _ => x) 0) 1
  change _ = read plus (r^2) (fun _ => x) 0 1 at h
  simpa [Form.Tprod, letters] using h

private theorem herm_close {r : ℂ} (hr : ‖r‖ ≤ 1/2^100) (x : Bool) (i j : Index) :
    ‖action (plus.T r (sign x)) i j - (Matrix.single 0 0 1 : Matrix Index Index ℝ) i j‖ ≤
      972405 * (100*‖r‖) := by
  have hs : ‖r^2‖ ≤ 1/256 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  have ht : ‖(sign x : ℂ)‖ = 1 := by cases x <;> simp [sign]
  have h := plus.T_entry_deviation hs ht
  have he : (↑((Matrix.single 0 0 1 : Matrix Index Index ℝ) i j) : ℂ) =
      (Matrix.single 0 0 1 : Matrix Index Index ℂ) i j := by simp [Matrix.single_apply, apply_ite Complex.ofReal]
  rw [← Complex.norm_real, Complex.ofReal_sub, real_action, he, ← corner_basis, complexAction,
    ← Matrix.sub_apply, ← mul_sub, ← sub_mul]
  apply herm_bound (by positivity)
  rintro ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.sub_apply, Matrix.single_apply]
  change ‖plus.T r (sign x) a c * conj (plus.T r (sign x) b d) -
    (if (0 : Index) = (a,b) ∧ (0 : Index) = (c,d) then 1 else 0)‖ ≤ _
  by_cases h₁ : (0 : Fin 21) = a ∧ (0 : Fin 21) = c
  · obtain ⟨rfl,rfl⟩ := h₁
    by_cases h₂ : (0 : Fin 21) = b ∧ (0 : Fin 21) = d
    · obtain ⟨rfl,rfl⟩ := h₂; simp [T_corner, Prod.ext_iff]
    · simpa [T_corner, Matrix.single_apply, Prod.ext_iff, h₂] using h b d
  · have hn : ¬ ((0 : Index) = (a,b) ∧ (0 : Index) = (c,d)) :=
      fun he => h₁ ⟨congrArg Prod.fst he.1, congrArg Prod.fst he.2⟩
    rw [ite_eq_right hn, sub_zero, norm_mul, RCLike.norm_conj]
    have ha := h a c
    rw [Matrix.single_apply, ite_eq_right h₁, sub_zero] at ha
    simpa using mul_le_mul ha (max_T hr x b d) (norm_nonneg _) (by positivity)


private theorem cube_close {r : ℝ} (hr : ‖r‖ ≤ 1/2^100) (x : Bool) (i j : Fin 4)
    (hij : ¬ (0 = i ∧ 0 = j)) :
    ‖Sym.cube ((Form.basic : Form ℝ).T r (sign x)) i j‖ ≤ 3*‖r‖ := by
  have ha : |r| ≤ 1 := by rw [Real.norm_eq_abs] at hr; linarith
  have h₂ : |r|^2 ≤ |r| := pow_le_of_le_one (abs_nonneg _) ha (by decide)
  have h₃ : |r|^3 ≤ |r| := pow_le_of_le_one (abs_nonneg _) ha (by decide)
  rw [basic_T]
  have ht : |(sign x : ℝ)| = 1 := by cases x <;> simp [sign]
  fin_cases i <;> fin_cases j <;>
    simp [Sym.cube, ht] at hij ⊢ <;>
    nlinarith [abs_nonneg r, sq_abs r]

theorem positive {r : ℝ} (hr : ‖r‖ ≤ 1/2^100) (x : Bool) (i j : Space) : 0 < pair r x i j := by
  have hc : ‖(r : ℂ)‖ ≤ 1/2^100 := by rwa [Complex.norm_real]
  apply Centering.positive 0 (ε := 972405*(100*‖r‖)) (by positivity) _ _ i j
  · norm_num [Space, Fintype.card_prod]; rw [Real.norm_eq_abs] at hr; linarith
  · rintro ⟨a,b⟩ ⟨c,d⟩
    rw [Matrix.sub_apply, ← Real.norm_eq_abs, raw, kroneckerMap_apply, Matrix.single_apply]
    by_cases h : 0 = a ∧ 0 = c
    · obtain ⟨rfl,rfl⟩ := h
      have h' := herm_close hc x b d
      rw [Complex.norm_real, Matrix.single_apply] at h'
      change ‖((Form.basic : Form ℝ).T r (sign x) 0 0)^3 * action (plus.T r (sign x)) b d - _‖ ≤ _
      rw [basic_T]; simpa [Prod.ext_iff] using h'
    · have hn : ¬ ((0 : Space) = (a,b) ∧ (0 : Space) = (c,d)) :=
        fun he => h ⟨congrArg Prod.fst he.1, congrArg Prod.fst he.2⟩
      rw [ite_eq_right hn, sub_zero, norm_mul]
      refine (mul_le_mul (cube_close hr x a c h) (action_bound zero_le_one (max_T hc x) b d)
        (norm_nonneg _) (by positivity)).trans ?_
      linarith [norm_nonneg r]

end StrictStability.Fold.Positive
