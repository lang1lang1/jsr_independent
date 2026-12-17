module

public import StrictStability.Hermitian
public import StrictStability.Symmetric

@[expose] public section

/-! Rationality of the coordinates for the quadratic generator of discriminant −11. -/

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Herm

def field11 : Subring ℂ where
  carrier := {z | ∃ a b : ℚ, z = a + b*u}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast;ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast;ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-11*b*d,a*d+b*c,?_⟩
    push_cast
    linear_combination b*d*u_sq

theorem rat_mem (a : ℚ) : (a : ℂ) ∈ field11 := ⟨a,0,by simp⟩
theorem u_mem : u ∈ field11 := ⟨0,1,by simp⟩

theorem real_rat {z : ℂ} (h : z ∈ field11) : ∃ a : ℚ, (a : ℝ) = z.re := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a, by simp [u]⟩

theorem conj_mem {z : ℂ} (h : z ∈ field11) : conj z ∈ field11 := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,-b,by simp⟩

theorem half_mem {z : ℂ} (h : z ∈ field11) : z/2 ∈ field11 := by
  simpa [div_eq_mul_inv] using field11.mul_mem h (rat_mem (1/2))

theorem div_mem {z : ℂ} (h : z ∈ field11) : z/(2*u) ∈ field11 := by
  have he : z/(2*u) = z*u*((-1/22 : ℚ) : ℂ) := by
    push_cast
    rw [div_eq_iff (mul_ne_zero (by norm_num) u_ne)]
    linear_combination z / 11 * u_sq
  rw [he]; exact field11.mul_mem (field11.mul_mem h u_mem) (rat_mem _)

variable {ι : Type} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
theorem unit_mem (p q : ι × ι) : unit p q ∈ field11 := by
  unfold unit; split; exact field11.one_mem; exact field11.zero_mem

omit [Fintype ι] in
theorem basis_mem (p q : ι × ι) : basis p q ∈ field11 := by
  simp only [basis, of_apply]; split_ifs
  · exact unit_mem _ _
  · exact field11.add_mem (unit_mem _ _) (field11.mul_mem u_mem (unit_mem _ _))
  · exact field11.sub_mem (unit_mem _ _) (field11.mul_mem u_mem (unit_mem _ _))

omit [Fintype ι] in
theorem dual_mem (p q : ι × ι) : dual p q ∈ field11 := by
  simp only [dual, of_apply]; split_ifs
  · exact unit_mem _ _
  · exact half_mem (field11.add_mem (unit_mem _ _) (unit_mem _ _))
  · exact div_mem (field11.sub_mem (unit_mem _ _) (unit_mem _ _))

omit [LinearOrder ι] in
theorem mul_mem {M N : Matrix ι ι ℂ} (hm : ∀ i j, M i j ∈ field11) (hn : ∀ i j, N i j ∈ field11)
    (i j : ι) : (M*N) i j ∈ field11 := by
  rw [Matrix.mul_apply]
  exact field11.sum_mem fun k _ => field11.mul_mem (hm _ _) (hn _ _)

theorem action_rat {M : Matrix ι ι ℂ} (hm : ∀ i j, M i j ∈ field11) : RationalEntries (action M) := by
  intro i j
  apply real_rat
  apply mul_mem dual_mem _ i j
  apply mul_mem _ basis_mem
  rintro ⟨a,b⟩ ⟨c,d⟩
  exact field11.mul_mem (hm a c) (conj_mem (hm b d))

def alpha : ℂ := (-1+u)/2

theorem alpha_root : alpha^2 + alpha + 3 = 0 := by
  unfold alpha; linear_combination u_sq / 4

theorem alpha_mem : alpha ∈ field11 := half_mem (field11.add_mem (field11.neg_mem field11.one_mem) u_mem)

abbrev plus : Form ℂ := .positive alpha alpha_root

private theorem coeff_mem {p : Polynomial ℂ} (q : Polynomial field11)
    (h : q.map field11.subtype = p) (i : ℕ) : p.coeff i ∈ field11 := by
  rw [← h, Polynomial.coeff_map]; exact (q.coeff i).2

theorem a_mem {r : ℂ} (hr : r ∈ field11) (i : Fin plus.dim) : plus.a (r^2) i ∈ field11 := by
  refine coeff_mem (positiveNum (Polynomial.C (⟨r^2, field11.pow_mem hr 2⟩ : field11)) (Polynomial.X^2)) ?_ _
  simp [Form.P, positiveNum, A]

theorem b_mem (i : Fin plus.dim) : plus.b i ∈ field11 := by
  refine coeff_mem (H11 (Polynomial.C (⟨alpha, alpha_mem⟩ : field11)) (Polynomial.X^2)) ?_ _
  simp [Form.Q, H11]

theorem T_mem {r : ℂ} (hr : r ∈ field11) (x : Bool) (i j : Fin plus.dim) :
    plus.T r (sign x) i j ∈ field11 := by
  have he (k : Fin plus.dim) : plus.e k ∈ field11 := by
    simp only [Form.e, Pi.single_apply]; split; exact field11.one_mem; exact field11.zero_mem
  have hs (k l : Fin plus.dim) : plus.shear k l ∈ field11 :=
    field11.mul_mem (field11.sub_mem (b_mem k) (he k)) (he l)
  have hid (k l : Fin plus.dim) : (1 : Square plus.dim ℂ) k l ∈ field11 := by
    rw [Matrix.one_apply]; split; exact field11.one_mem; exact field11.zero_mem
  have ht : sign x ∈ field11 := by
    unfold sign; split; exact field11.one_mem; exact field11.neg_mem field11.one_mem
  refine mul_mem (mul_mem (fun k l => field11.sub_mem (hid k l) (hs k l)) ?_)
    (fun k l => field11.add_mem (hid k l) (hs k l)) i j
  intro k l
  simp only [Companion.step, of_apply]
  apply field11.add_mem
  · split
    · exact field11.sub_mem (b_mem k) (field11.mul_mem (field11.mul_mem ht hr) (a_mem hr k))
    · exact field11.zero_mem
  · split_ifs <;> first | exact field11.zero_mem | exact field11.mul_mem ht hr

end StrictStability.Fold.Herm
