module

public import StrictStability.SignedScalars
public import StrictStability.Positive

@[expose] public section

/-! The signed tensor representation in dimensions 63 and 126. -/

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Signed

abbrev minus : Form ℂ := .signed ω root
abbrev Space := Fin 3 × Fin 21
abbrev Double := Space ⊕ Space

private theorem mul_mem {ι : Type} [Fintype ι] {M N : Matrix ι ι ℂ}
    (hm : ∀ i j, M i j ∈ cyclo) (hn : ∀ i j, N i j ∈ cyclo) (i j : ι) : (M*N) i j ∈ cyclo := by
  rw [Matrix.mul_apply]
  exact cyclo.sum_mem fun k _ => cyclo.mul_mem (hm _ _) (hn _ _)

private theorem coeff_mem {p : Polynomial ℂ} (q : Polynomial cyclo)
    (h : q.map cyclo.subtype = p) (i : ℕ) : p.coeff i ∈ cyclo := by
  rw [← h, Polynomial.coeff_map]; exact (q.coeff i).2

theorem a_mem {r : ℂ} (hr : r ∈ cyclo) (i : Fin minus.dim) : minus.a (r^2) i ∈ cyclo := by
  refine coeff_mem (signedNum (Polynomial.C (⟨ω, omega_mem⟩ : cyclo)) (Polynomial.C (⟨r^2, cyclo.pow_mem hr 2⟩ : cyclo)) (Polynomial.X^2)) ?_ _
  simp [Form.P, signedNum, W, A]

theorem b_mem (i : Fin minus.dim) : minus.b i ∈ cyclo := by
  refine coeff_mem (signedDen (Polynomial.C (⟨ω, omega_mem⟩ : cyclo)) (Polynomial.X^2)) ?_ _
  simp [Form.Q, signedDen, W, A]

theorem T_mem {r : ℂ} (hr : r ∈ cyclo) (x : Bool) (i j : Fin minus.dim) :
    minus.T r (sign x) i j ∈ cyclo := by
  have he (k : Fin minus.dim) : minus.e k ∈ cyclo := by
    simp only [Form.e, Pi.single_apply]; split; exact cyclo.one_mem; exact cyclo.zero_mem
  have hs (k l : Fin minus.dim) : minus.shear k l ∈ cyclo :=
    cyclo.mul_mem (cyclo.sub_mem (b_mem k) (he k)) (he l)
  have hid (k l : Fin minus.dim) : (1 : Square minus.dim ℂ) k l ∈ cyclo := by
    rw [Matrix.one_apply]; split; exact cyclo.one_mem; exact cyclo.zero_mem
  have ht : sign x ∈ cyclo := by
    unfold sign; split; exact cyclo.one_mem; exact cyclo.neg_mem cyclo.one_mem
  refine mul_mem (mul_mem (fun k l => cyclo.sub_mem (hid k l) (hs k l)) ?_)
    (fun k l => cyclo.add_mem (hid k l) (hs k l)) i j
  intro k l
  simp only [Companion.step, of_apply]
  apply cyclo.add_mem
  · split
    · exact cyclo.sub_mem (b_mem k) (cyclo.mul_mem (cyclo.mul_mem ht hr) (a_mem hr k))
    · exact cyclo.zero_mem
  · split_ifs <;> first | exact cyclo.zero_mem | exact cyclo.mul_mem ht hr

def raw (r : ℂ) (x : Bool) : Matrix Space Space ℂ :=
  Sym.square ((Form.basic : Form ℂ).T r (sign x)) ⊗ₖ minus.T r (sign x)

theorem raw_mem (r : ℚ) (x : Bool) (i j : Space) : raw r x i j ∈ cyclo := by
  apply cyclo.mul_mem _ (T_mem (rat_mem r) x i.2 j.2)
  rw [Positive.basic_T]
  let M : Square 2 ℚ := !![1, sign x*r; -(sign x*r), 0]
  convert rat_mem (Sym.square M i.1 j.1) using 1
  generalize i.1 = k
  generalize j.1 = l
  fin_cases k <;> fin_cases l <;> cases x <;> simp [M, Sym.square, sign]

theorem det_raw (r : ℂ) (x : Bool) : (raw r x).det = r^186 := by
  have ht : (sign x : ℂ)^2 = 1 := by unfold sign; split <;> simp
  rw [raw, det_kronecker, Sym.det_square, Form.det_T_basic r ht, Form.det_T_signed root r ht,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]

theorem exists_pair (r : ℚ) (x : Bool) : ∃ R : Matrix Double Double ℚ,
    transform * (Rat.castHom ℂ).mapMatrix R = splitRep (raw r x) * transform := by
  have h (i j : Space) : ∃ a b : ℚ, raw r x i j = a + b*ω := raw_mem r x i j
  choose A B hab using h
  exact ⟨expand (Matrix.of A) (Matrix.of B), intertwine hab⟩

def pair (r : ℚ) (x : Bool) : Matrix Double Double ℚ := (exists_pair r x).choose

theorem pair_spec (r : ℚ) (x : Bool) :
    transform * (Rat.castHom ℂ).mapMatrix (pair r x) = splitRep (raw r x) * transform :=
  (exists_pair r x).choose_spec

theorem det_pair (r : ℚ) (x : Bool) : (pair r x).det = r^372 := by
  apply Rat.cast_injective (α := ℂ)
  rw [det_of_intertwine (pair_spec r x), det_raw, map_pow, map_ratCast, ← pow_add, Rat.cast_pow]

def index : Double ≃ Fin 126 := Fintype.equivFinOfCardEq (by simp [Double, Space])

def rational (r : ℚ) (x : Bool) : Square 126 ℚ := Matrix.reindex index index (pair r x)

theorem det_rational (r : ℚ) (x : Bool) : (rational r x).det = r^372 := by
  rw [rational, det_reindex_self, det_pair]

theorem word_spec (r : ℚ) (w : List Bool) :
    transform * (Rat.castHom ℂ).mapMatrix (w.map (pair r)).reverse.prod =
      splitRep (w.map (raw r)).reverse.prod * transform := by
  induction w with
  | nil => simp [split_one]
  | cons x w ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, map_mul]
    rw [← mul_assoc, ih, mul_assoc, pair_spec, ← mul_assoc, ← split_mul]

theorem raw_word (r : ℂ) (x : Signs) (a : ℤ) (n : ℕ) :
    ((block x (a+1) n).map (raw r)).reverse.prod =
      Sym.square ((Form.basic : Form ℂ).Tprod r (letters x a) n) ⊗ₖ
        minus.Tprod r (letters x a) n := by
  induction n with
  | zero => simp [Form.Tprod, Sym.square_one, block]
  | succ n ih =>
    rw [block_add, List.map_append, List.reverse_append, List.prod_append, ih]
    simp only [Form.Tprod, List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.prod_cons, Sym.square_mul, mul_kronecker_mul]
    rw [show block x (a+1+n) 1 = [x (a+↑(n+1 : ℕ))] by simp [block, List.ofFn_succ, add_assoc, add_comm (1 : ℤ)]]
    simp [raw, letters]

theorem raw_corner (r : ℂ) (x : Signs) (a : ℤ) (n : ℕ) :
    ‖((block x (a+1) n).map (raw r)).reverse.prod 0 0‖^2 = weight minus (r^2) 4 x a n := by
  rw [raw_word]
  change ‖((Form.basic : Form ℂ).Tprod r (letters x a) n 0 0)^2 *
    minus.Tprod r (letters x a) n 0 0‖^2 = _
  rw [norm_mul, norm_pow, mul_pow, ← pow_mul, Form.Tprod_entry _ _ (sq_letters x a),
    Form.Tprod_entry _ _ (sq_letters x a)]
  rfl

theorem rational_word (r : ℚ) (w : List Bool) :
    (w.map (rational r)).reverse.prod = reindex index index (w.map (pair r)).reverse.prod := by
  change _ = reindexAlgEquiv ℚ ℚ index _
  rw [map_list_prod, List.map_reverse, List.map_map]
  rfl

end StrictStability.Fold.Signed



