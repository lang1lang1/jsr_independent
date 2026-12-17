module

public import StrictStability.FoldForms
public import StrictStability.Radius

@[expose] public section

/-! The finite companion realization before conjugating the initial column to `e₁`. -/

noncomputable section
namespace StrictStability.Fold.Companion
open PowerSeries Matrix

variable {K : Type*} [Field K] {d : ℕ} [NeZero d]

abbrev Vec (d : ℕ) (K : Type*) := Fin d → K
abbrev Mat (d : ℕ) (K : Type*) := Matrix (Fin d) (Fin d) K

def atRow (v : Vec d K) (i : ℕ) := if h : i < d then v ⟨i, h⟩ else 0

/-- `a i` is the coefficient of degree `i+1` in the dilated numerator;
`b i` is the coefficient of degree `i` in the dilated denominator. -/
def step (a b : Vec d K) (r t : K) : Mat d K := Matrix.of fun i j =>
  (if j = 0 then b i - t*r*a i else 0) +
  (if h : i.val+1 < d then if j = ⟨i.val+1,h⟩ then t*r else 0 else 0)

theorem step_apply (a b v : Vec d K) (r t : K) (i : Fin d) :
    (step a b r t *ᵥ v) i = b i * v 0 + t*r*(atRow v (i.val+1) - a i * v 0) := by
  simp only [step, mulVec, dotProduct, of_apply, add_mul, Finset.sum_add_distrib]
  unfold atRow
  split <;> simp [ite_mul] <;> ring

def product (a b : Vec d K) (r : K) (x : ℕ → K) (n : ℕ) : Mat d K :=
  ((List.range n).map (fun j => step a b r (x (j+1)))).reverse.prod

theorem product_succ (a b : Vec d K) (r : K) (x : ℕ → K) (n : ℕ) :
    product a b r x (n+1) = step a b r (x (n+1)) * product a b r x n := by
  simp [product, List.range_succ]

def state (a b : Vec d K) (r : K) (x : ℕ → K) (n : ℕ) := product a b r x n *ᵥ b

def series (a b : Vec d K) (r : K) (x : ℕ → K) (i : ℕ) : PowerSeries K :=
  mk fun n => prefixSign x n * atRow (state a b r x n) i

omit [NeZero d] in
@[simp] theorem atRow_val (v : Vec d K) (i : Fin d) : atRow v i.val = v i := by simp [atRow]

@[simp] theorem atRow_zero (v : Vec d K) : atRow v 0 = v 0 := by
  simpa using atRow_val v (0 : Fin d)

theorem series_row (a b : Vec d K) (r : K) {x : ℕ → K} (hx : ∀ i, x i ^ 2 = 1) (i : Fin d) :
    series a b r x i.val = C (b i) * rhs x (series a b r x 0) +
      C r * X * (series a b r x (i.val+1) - C (a i) * series a b r x 0) := by
  ext n
  cases n with
  | zero =>
    rw [map_add, coeff_C_mul, rhs_zero, mul_one, coeff_zero_eq_constantCoeff_apply
      (C r * X * _), map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul, add_zero]
    simp [series, state, product, prefixSign]
  | succ n =>
    rw [map_add, coeff_C_mul, rhs_succ, mul_assoc (C r), coeff_C_mul, coeff_succ_X_mul,
      map_sub, coeff_C_mul]
    simp only [series, coeff_mk, atRow_val, atRow_zero, prefixSign_succ]
    have he : state a b r x (n+1) = step a b r (x (n+1)) *ᵥ state a b r x n := by
      rw [state, product_succ, ← mulVec_mulVec, state]
    rw [he, step_apply]
    linear_combination prefixSign x n * r * (atRow (state a b r x n) (i.val+1) -
      a i * state a b r x n 0) * hx (n+1)

def numerator (a : Vec d K) (r : K) : PowerSeries K :=
  1 + ∑ i ∈ Finset.range d, (C r * X)^(i+1) * C (atRow a i)

def denominator (b : Vec d K) (r : K) : PowerSeries K :=
  ∑ i ∈ Finset.range d, (C r * X)^i * C (atRow b i)

theorem resolvent (a b : Vec d K) (r : K) {x : ℕ → K} (hx : ∀ i, x i ^ 2 = 1) :
    numerator a r * series a b r x 0 = denominator b r * rhs x (series a b r x 0) := by
  let W := series a b r x
  let R := C r * X
  have hend : W d = 0 := by
    ext n
    rw [show W d = series a b r x d from rfl, series, coeff_mk, map_zero]
    simp [atRow]
  have hrow (i : ℕ) (hi : i ∈ Finset.range d) :
      R^(i+1)*W (i+1) - R^i*W i =
      R^(i+1)*C (atRow a i)*W 0 - R^i*C (atRow b i)*rhs x (W 0) := by
    have he : W i = C (atRow b i) * rhs x (W 0) +
        R * (W (i+1) - C (atRow a i) * W 0) := by
      simpa only [atRow, dite_eq_left (Finset.mem_range.mp hi)] using
        series_row a b r hx ⟨i, Finset.mem_range.mp hi⟩
    rw [he, pow_succ]
    ring
  have h := Finset.sum_congr rfl hrow
  rw [Finset.sum_range_sub (fun i => R^i * W i), hend, mul_zero, pow_zero, one_mul,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h
  change (1 + ∑ i ∈ Finset.range d, R^(i+1)*C (atRow a i)) * W 0 =
    (∑ i ∈ Finset.range d, R^i*C (atRow b i)) * rhs x (W 0)
  linear_combination -h

theorem entry_eq (a b : Vec d K) (r : K) {x : ℕ → K} (hx : ∀ i, x i ^ 2 = 1)
    {g : PowerSeries K} (hg : constantCoeff g = 1) (hb : constantCoeff (denominator b r) = 1)
    (hfrac : denominator b r * double g = numerator a r) (n : ℕ) :
    (product a b r x n *ᵥ b) 0 = entry g x n := by
  have hs : Solves g x (series a b r x 0) := by
    have hu : IsUnit (denominator b r) := by rw [isUnit_iff_constantCoeff, hb]; exact isUnit_one
    apply hu.mul_left_cancel
    rw [← mul_assoc, hfrac, resolvent a b r hx]
  have hp : prefixSign x n ^ 2 = 1 := by
    unfold prefixSign
    rw [← Finset.prod_pow]
    simp [hx]
  rw [entry, ← hs.unique (signedSeries_solves hg x) hg, series, coeff_mk, atRow_zero,
    ← mul_assoc, ← pow_two, hp, one_mul]
  rfl

end StrictStability.Fold.Companion

