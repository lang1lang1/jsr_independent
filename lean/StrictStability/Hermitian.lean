module

public import StrictStability.Centering

@[expose] public section

/-! Complexification of the Hermitian representation in real coordinates. -/

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Herm

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- The imaginary generator used in the alternating basis vectors. -/
def u : ℂ := Real.sqrt 11 * Complex.I

theorem u_sq : u ^ 2 = -11 := by
  rw [u, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.I_sq]; norm_num

theorem u_ne : u ≠ 0 := by simp [u]

@[simp] theorem conj_u : conj u = -u := by simp [u]

def unit (a b : ι × ι) : ℂ := if a = b then 1 else 0

def basis : Matrix (ι × ι) (ι × ι) ℂ := Matrix.of fun p q =>
  if p.1 = p.2 then unit p q else if p.1 < p.2 then unit p q + u * unit p.swap q
    else unit p.swap q - u * unit p q

def dual : Matrix (ι × ι) (ι × ι) ℂ := Matrix.of fun p q =>
  if p.1 = p.2 then unit p q else if p.1 < p.2 then (unit p q + unit p.swap q)/2
    else (unit p.swap q - unit p q)/(2*u)

omit [Fintype ι] in
private theorem basis_swap (p q : ι × ι) : conj (basis p q) = basis p.swap q := by
  rcases p with ⟨i,j⟩
  rcases lt_trichotomy i j with h|h|h
  · simp [basis, unit, h.ne, h, not_lt.mpr h.le, h.ne', apply_ite (conj : ℂ → ℂ), sub_eq_add_neg]; split <;> simp
  · subst j; simp [basis, unit, apply_ite (conj : ℂ → ℂ)]
  · simp [basis, unit, h.ne, h, not_lt.mpr h.le, h.ne', apply_ite (conj : ℂ → ℂ)]; split_ifs <;> ring

theorem row (M : Matrix (ι × ι) (ι × ι) ℂ) (p q : ι × ι) :
    (dual * M : Matrix (ι × ι) (ι × ι) ℂ) p q = if p.1 = p.2 then M p q else if p.1 < p.2 then (M p q + M p.swap q)/2
    else (M p.swap q - M p q)/(2*u) := by
  rw [Matrix.mul_apply]
  simp only [dual, of_apply]
  split_ifs <;> simp [unit, div_mul_eq_mul_div, add_mul, sub_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul]

theorem dual_basis : (dual * basis : Matrix (ι × ι) (ι × ι) ℂ) = 1 := by
  ext ⟨i,j⟩ q
  rw [row, Matrix.one_apply]
  change _ = unit (i,j) q
  rcases lt_trichotomy i j with h|h|h
  · simp [basis, h, h.ne, h.ne', not_lt.mpr h.le]
  · subst j; simp [basis]
  · simp [basis, h, h.ne, h.ne', not_lt.mpr h.le]; field_simp [u_ne]; ring

theorem basis_dual : (basis * dual : Matrix (ι × ι) (ι × ι) ℂ) = 1 :=
  mul_eq_one_comm.mp dual_basis

def act (M : Matrix ι ι ℂ) := M ⊗ₖ M.map (conj : ℂ → ℂ)

def complexAction (M : Matrix ι ι ℂ) := dual * (act M * basis)

def action (M : Matrix ι ι ℂ) := (complexAction M).map Complex.re

private theorem fixed (M : Matrix ι ι ℂ) (p q : ι × ι) :
    conj ((act M * basis : Matrix (ι × ι) (ι × ι) ℂ) p q) = (act M * basis : Matrix (ι × ι) (ι × ι) ℂ) p.swap q := by
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  apply Fintype.sum_equiv (Equiv.prodComm ι ι)
  rintro ⟨i,j⟩
  simp [act, basis_swap, mul_comm]

theorem real_action (M : Matrix ι ι ℂ) (p q : ι × ι) :
    (action M p q : ℂ) = complexAction M p q := by
  rw [action, map_apply, ← Complex.conj_eq_iff_re, complexAction, row]
  rcases p with ⟨i,j⟩
  by_cases h : i = j
  · subst j; simp [fixed]
  simp only [h, ↓reduceIte]
  split
  · simp [fixed, add_comm, map_ofNat]
  · simp [fixed, div_neg, map_ofNat]; ring

theorem complex_mul (M N : Matrix ι ι ℂ) : complexAction (M*N) = complexAction M * complexAction N := by
  have he : act (M*N) = act M * act N := by
    rw [act, act, act, ← mul_kronecker_mul]
    congr 1
    ext; simp [Matrix.mul_apply]
  simp only [complexAction, he, mul_assoc]
  rw [← mul_assoc basis dual, basis_dual, one_mul]

theorem action_mul (M N : Matrix ι ι ℂ) : action (M*N) = action M * action N := by
  ext p q
  apply Complex.ofReal_injective
  rw [real_action, complex_mul, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, real_action]

theorem action_one : action (1 : Matrix ι ι ℂ) = 1 := by
  have he : act (1 : Matrix ι ι ℂ) = 1 := by
    unfold act
    rw [show (1 : Matrix ι ι ℂ).map (conj : ℂ → ℂ) = 1 by ext; simp [Matrix.one_apply, apply_ite (conj : ℂ → ℂ)],
      one_kronecker_one]
  ext i j
  simp [action, complexAction, he, dual_basis, Matrix.one_apply, apply_ite Complex.re]

theorem action_entry (M : Matrix ι ι ℂ) (i j : ι) : action M (i,i) (j,j) = ‖M i j‖^2 := by
  apply Complex.ofReal_injective
  rw [real_action, complexAction, row, ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single (j,j)]
  · simp [act, basis, unit, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · rintro ⟨k,l⟩ _ h
    have h' : (l,k) ≠ (j,j) := by simp_all [Prod.mk.injEq, and_comm]
    simp only [basis, of_apply, unit, Prod.swap_prod_mk, h, h', ↓reduceIte]
    split_ifs <;> ring
  · simp

theorem det_action (M : Matrix ι ι ℂ) : (action M).det = ‖M.det‖^(2*Fintype.card ι) := by
  have hc : Complex.ofRealHom.mapMatrix (action M) = complexAction M := by
    ext i j; exact real_action M i j
  have hd := congrArg Matrix.det (dual_basis (ι := ι))
  rw [det_mul, det_one] at hd
  apply Complex.ofReal_injective
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det, hc, complexAction, det_mul, det_mul, mul_left_comm, hd, mul_one,
    act, det_kronecker, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← mul_pow,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
  simp

theorem u_bounds : 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 4 := by
  have h : ‖u‖^2 = 11 := by rw [← norm_pow, u_sq]; norm_num
  constructor <;> nlinarith [norm_nonneg u]

omit [Fintype ι] in
theorem basis_bound (p q : ι × ι) : ‖basis p q‖ ≤ 5 := by
  have h (a b : ι × ι) : ‖unit a b‖ ≤ 1 := by unfold unit; split <;> simp
  have hu (a b : ι × ι) : ‖u * unit a b‖ ≤ 4 := by
    rw [norm_mul]; simpa using mul_le_mul u_bounds.2 (h a b) (norm_nonneg _) (by norm_num)
  simp only [basis, of_apply]
  split_ifs
  · exact (h _ _).trans (by norm_num)
  · exact (norm_add_le ..).trans (by linarith [h p q, hu p.swap q])
  · exact (norm_sub_le ..).trans (by linarith [h p.swap q, hu p q])

omit [Fintype ι] in
theorem dual_bound (p q : ι × ι) : ‖dual p q‖ ≤ 1 := by
  have h (a b : ι × ι) : ‖unit a b‖ ≤ 1 := by unfold unit; split <;> simp
  simp only [dual, of_apply]
  split_ifs
  · exact h _ _
  · rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    exact (norm_add_le ..).trans (by linarith [h p q, h p.swap q])
  · rw [norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by have := u_bounds.1; positivity)]
    exact (norm_sub_le ..).trans (by linarith [h p q, h p.swap q, u_bounds.1])

end StrictStability.Fold.Herm
