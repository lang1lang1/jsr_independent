module

public import StrictStability.Quadratic
public import StrictStability.CompanionBounds
public import StrictStability.CompanionDet

@[expose] public section

/-! The real tensor representation of order 1764. -/

open Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Fold.Positive
open Herm

abbrev Space := Fin 4 × (Fin 21 × Fin 21)

def raw (r : ℝ) (x : Bool) : Matrix Space Space ℝ :=
  Sym.cube ((Form.basic : Form ℝ).T r (sign x)) ⊗ₖ Herm.action (plus.T r (sign x))

def pair (r : ℝ) := Centering.change (0 : Space) ∘ raw r

theorem basic_T {K : Type} [Field K] (r t : K) :
    (Form.basic : Form K).T r t = (!![1, t*r; -(t*r), 0] : Square 2 K) := by
  have hb : (Form.basic : Form K).b = (Form.basic : Form K).e := by
    funext i
    change Fin 2 at i
    fin_cases i <;> simp [Form.b, Form.e, Form.Q, Form.dim, Polynomial.coeff_one]
  have hs : (Form.basic : Form K).shear = 0 := by simp [Form.shear, hb]
  rw [Form.T, Form.Linv, Form.L, hs, sub_zero, add_zero, mul_one, one_mul, hb]
  ext i j
  change Fin 2 at i j
  simp only [Companion.step, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Form.dim, Form.a, Form.P, A, Form.e, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]

theorem raw_rat (r : ℚ) (x : Bool) : RationalEntries (raw r x) := by
  apply RationalEntries.tensor (Sym.cube_rat _) (action_rat (T_mem (rat_mem r) x))
  rw [basic_T]
  intro i j
  refine ⟨(!![1, sign x*r; -(sign x*r), 0] : Square 2 ℚ) i j, ?_⟩
  fin_cases i <;> fin_cases j <;> cases x <;> simp [sign]

theorem rational (r : ℚ) (x : Bool) : RationalEntries (pair r x) := Centering.change_rat _ (raw_rat r x)

theorem basic_complex (r : ℝ) (x : Signs) (a : ℤ) (n : ℕ) :
    Complex.ofRealHom.mapMatrix ((Form.basic : Form ℝ).Tprod r (letters x a) n) =
      (Form.basic : Form ℂ).Tprod (r : ℂ) (letters x a) n := by
  induction n with
  | zero => simp [Form.Tprod]
  | succ n ih =>
    simp only [Form.Tprod, List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.prod_cons, map_mul] at ih ⊢
    rw [ih, basic_T, basic_T]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, letters, sign, apply_ite Complex.ofReal]

theorem basic_read (r : ℝ) (x : Signs) (a : ℤ) (n : ℕ) :
    ‖read .basic ((r : ℂ)^2) x a n‖ = ‖read .basic (r^2) x a n‖ := by
  have he := congrArg (fun M : Square 2 ℂ => M 0 0) (basic_complex r x a n)
  simp only [RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe] at he
  rw [Form.Tprod_entry _ _ (sq_letters x a), Form.Tprod_entry _ _ (sq_letters x a)] at he
  rw [read, ← he, Complex.norm_real]; rfl

theorem raw_word (r : ℝ) (x : Signs) (a : ℤ) (n : ℕ) :
    wordProd (raw r) (block x (a+1) n) =
      Sym.cube ((Form.basic : Form ℝ).Tprod r (letters x a) n) ⊗ₖ
        Herm.action (plus.Tprod r (letters x a) n) := by
  induction n with
  | zero => simp only [Form.Tprod, List.range_zero, List.map_nil, List.reverse_nil, List.prod_nil, Sym.cube_one, action_one, one_kronecker_one]; simp [block]
  | succ n ih =>
    rw [block_add, wordProd_append, ih]
    simp only [Form.Tprod, List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.prod_cons, Sym.cube_mul, action_mul, mul_kronecker_mul]
    rw [show block x (a+1+n) 1 = [x (a+↑(n+1 : ℕ))] by simp [block, List.ofFn_succ, add_assoc, add_comm (1 : ℤ)]]
    simp [wordProd, raw, letters]

def mass (r : ℝ) := weight plus ((r : ℂ)^2) 3

theorem raw_corner (r : ℝ) (x : Signs) (a : ℤ) (n : ℕ) :
    ‖wordProd (raw r) (block x (a+1) n) 0 0‖ = mass r x a n := by
  rw [raw_word]
  change ‖((Form.basic : Form ℝ).Tprod r (letters x a) n 0 0)^3 *
    Herm.action (plus.Tprod r (letters x a) n) (0,0) (0,0)‖ = _
  rw [action_entry, norm_mul, norm_pow, Real.norm_of_nonneg (sq_nonneg _), Form.Tprod_entry _ _ (sq_letters x a),
    Form.Tprod_entry _ _ (sq_letters x a), mass, weight, basic_read]; rfl


theorem det_pair (r : ℝ) (x : Bool) : (pair r x).det = r^8652 := by
  have hd := congrArg Matrix.det (Centering.basis_dual (0 : Space))
  rw [det_mul, det_one] at hd
  have hs {K : Type} [NormedField K] : (sign x : K)^2 = 1 := by cases x <;> simp [sign]
  rw [pair, Function.comp_apply, Centering.change, det_mul, det_mul, mul_right_comm, hd, one_mul,
    raw, det_kronecker, Sym.det_cube, Form.det_T_basic r hs, det_action,
    Form.det_T_positive alpha_root _ hs, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Even.pow_abs (by decide : Even 20)]
  simp only [Fintype.card_prod, Fintype.card_fin, ← pow_mul, ← pow_add]

set_option maxHeartbeats 1600000 in
theorem cube_bound {M : Square 2 ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, ‖M i j‖ ≤ b)
    (i j : Fin 4) : ‖Sym.cube M i j‖ ≤ 3*b^3 := by
  have hm (a b' c : ℝ) (ha : ‖a‖ ≤ b) (hb' : ‖b'‖ ≤ b) (hc : ‖c‖ ≤ b) :
      ‖a‖*‖b'‖*‖c‖ ≤ b^3 := by rw [pow_succ, sq]; gcongr
  have h3 (i j k l m n : Fin 2) := hm _ _ _ (h i j) (h k l) (h m n)
  have h0 : 0 ≤ b^3 := by positivity
  fin_cases i <;> fin_cases j <;> simp [Sym.cube, -Real.norm_eq_abs] <;>
    try apply (norm_add_le ..).trans
  all_goals try simp only [norm_mul, norm_pow, Real.norm_ofNat]
  all_goals first
    | exact (pow_le_pow_left₀ (norm_nonneg _) (h _ _) 3).trans (by linarith)
    | linarith only [h0, h3 0 0 0 0 0 1, h3 0 0 0 1 0 1, h3 0 0 0 0 1 0, h3 0 0 0 0 1 1, h3 0 0 0 1 1 0, h3 0 0 0 1 1 1, h3 0 1 0 1 1 0, h3 0 1 0 1 1 1, h3 0 0 1 0 1 0, h3 0 0 1 0 1 1, h3 0 1 1 0 1 0, h3 0 0 1 1 1 1, h3 0 1 1 0 1 1, h3 0 1 1 1 1 1, h3 1 0 1 0 1 1, h3 1 0 1 1 1 1]

end StrictStability.Fold.Positive
