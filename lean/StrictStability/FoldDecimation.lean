module

public import StrictStability.FoldKernel
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

/-! Decimation of the prefix recurrence, in formal power series. -/

noncomputable section
namespace StrictStability.Fold
open PowerSeries
variable {K : Type*} [CommRing K]

abbrev double (f : PowerSeries K) := expand 2 (by decide) f
abbrev twist (f : PowerSeries K) := rescale (-1) f

def evenPart (z : PowerSeries K) := mk fun i => coeff (2*i) z
def oddPart (z : PowerSeries K) := mk fun i => coeff (2*i+1) z

theorem split_series (z : PowerSeries K) :
    z = double (evenPart z) + X * double (oddPart z) := by
  ext n
  rcases Nat.even_or_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi, ← two_mul, map_add, double, coeff_expand_mul, evenPart, coeff_mk]
    rcases i with _ | i
    · simp [coeff_zero_eq_constantCoeff]
    · rw [show 2*(i+1) = 2*i+1+1 by omega, coeff_succ_X_mul,
        coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
  · rw [hi, map_add, double, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add,
      coeff_succ_X_mul, double, coeff_expand_mul, oddPart, coeff_mk]

theorem even_mul (g z : PowerSeries K) : evenPart (double g * z) = g * evenPart z := by
  have h : double g * z = double (g * evenPart z) + X * double (g * oddPart z) := by
    conv_lhs => rw [split_series z]
    simp only [double, map_mul]
    ring
  ext n
  rw [evenPart, coeff_mk, h, map_add, double, coeff_expand_mul]
  rcases n with _ | n
  · simp [coeff_zero_eq_constantCoeff]
  · rw [show 2*(n+1) = 2*n+1+1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]

theorem odd_mul (g z : PowerSeries K) : oddPart (double g * z) = g * oddPart z := by
  have h : double g * z = double (g * evenPart z) + X * double (g * oddPart z) := by
    conv_lhs => rw [split_series z]
    simp only [double, map_mul]
    ring
  ext n
  rw [oddPart, coeff_mk, h, map_add, double, coeff_expand_of_not_dvd _ _ _ (by omega),
    zero_add, coeff_succ_X_mul, double, coeff_expand_mul]

/-- The sign at position zero is unused. -/
def rhs (x : ℕ → K) (z : PowerSeries K) : PowerSeries K :=
  mk fun n => match n with
  | 0 => 1
  | i+1 => x (i+1) * coeff i z

@[simp] theorem rhs_zero (x : ℕ → K) (z : PowerSeries K) : coeff 0 (rhs x z) = 1 := by
  rw [rhs, coeff_mk]

@[simp] theorem rhs_succ (x : ℕ → K) (z : PowerSeries K) (i : ℕ) :
    coeff (i+1) (rhs x z) = x (i+1) * coeff i z := by rw [rhs, coeff_mk]

def Solves (g : PowerSeries K) (x : ℕ → K) (z : PowerSeries K) : Prop :=
  double g * z = rhs x z

theorem split_solution {g z : PowerSeries K} {x y : ℕ → K} {e : K}
    (hz : Solves g x z) (hx : ∀ i, x (2*i+1) = e * (-1)^i) (hy : ∀ i, x (2*i) = y i) :
    g * evenPart z = rhs y (oddPart z) ∧ g * oddPart z = C e * twist (evenPart z) := by
  unfold Solves at hz
  constructor
  · rw [← even_mul, hz]
    ext n
    rw [evenPart, coeff_mk]
    cases n with
    | zero => simp
    | succ n => rw [show 2*(n+1) = 2*n+1+1 by omega, rhs_succ, rhs_succ,
        show 2*n+1+1 = 2*(n+1) by omega, hy, oddPart, coeff_mk]
  · rw [← odd_mul, hz]
    ext n
    rw [oddPart, coeff_mk, rhs_succ, hx, coeff_C_mul, twist, coeff_rescale,
      evenPart, coeff_mk, mul_assoc]

def q (e : K) : ℕ → K
  | 0 => e
  | i+1 => e * (-1)^(i+1) * q e i

theorem q_two {e : K} (he : e^2 = 1) (n : ℕ) : q e (n+2) = -q e n := by
  rw [q, q, pow_succ (-1 : K) (n+1)]
  have hi : ((-1 : K)^(n+1))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  calc
    _ = -(e^2 * ((-1 : K)^(n+1))^2) * q e n := by ring
    _ = _ := by rw [he, hi]; ring

theorem q_add {e : K} (he : e^2 = 1) (j n : ℕ) :
    q e (2*j+n) = (-1)^j * q e n := by
  induction j with
  | zero => simp
  | succ j ih => rw [show 2*(j+1)+n = 2*j+n+2 by omega, q_two he, ih, pow_succ]; ring

def gauge (e : K) (z : PowerSeries K) := mk fun n => q e n * coeff n z

theorem gauge_mul {e : K} (he : e^2 = 1) (h v : PowerSeries K) :
    gauge e (double (twist h) * v) = double h * gauge e v := by
  ext n
  rw [gauge, coeff_mk, coeff_mul, Finset.mul_sum, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  change q e n * (coeff i (double (twist h)) * coeff j v) =
    coeff i (double h) * coeff j (mk fun k => q e k * coeff k v)
  have hsum : i+j = n := Finset.mem_antidiagonal.mp hij
  rw [coeff_mk, ← hsum]
  by_cases hi : 2 ∣ i
  · obtain ⟨k, rfl⟩ := hi
    rw [q_add he, double, coeff_expand_mul, double, coeff_expand_mul, twist, coeff_rescale]
    have hp : ((-1 : K)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
    linear_combination q e j * coeff k h * coeff j v * hp
  · rw [double, coeff_expand_of_not_dvd _ _ _ hi, double, coeff_expand_of_not_dvd _ _ _ hi]
    ring

theorem gauge_rhs {e : K} (he : e^2 = 1) (y : ℕ → K) (v : PowerSeries K) :
    gauge e (C e * twist (rhs y v)) = rhs y (gauge e v) := by
  ext n
  rw [gauge, coeff_mk, coeff_C_mul, twist, coeff_rescale]
  cases n with
  | zero => rw [q, rhs_zero, rhs_zero, pow_zero]; linear_combination he
  | succ n =>
    rw [q, rhs_succ, rhs_succ, gauge, coeff_mk]
    have hi : ((-1 : K)^(n+1))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
    calc
      _ = e^2 * ((-1 : K)^(n+1))^2 * (y (n+1) * (q e n * coeff n v)) := by ring
      _ = _ := by rw [he, hi, one_mul, one_mul]

/-- The squaring relation uses the conjugate coarse kernel as `h`. -/
theorem decimate_solution {g h z : PowerSeries K} {x y : ℕ → K} {e : K}
    (hs : twist g * g = double (twist h)) (he : e^2 = 1)
    (hz : Solves g x z) (hx : ∀ i, x (2*i+1) = e * (-1)^i) (hy : ∀ i, x (2*i) = y i) :
    Solves h y (gauge e (oddPart z)) := by
  obtain ⟨hE, hO⟩ := split_solution hz hx hy
  rw [Solves, ← gauge_mul he, ← hs, mul_assoc, hO, mul_left_comm (twist g),
    twist, twist, ← map_mul, hE]
  exact gauge_rhs he y _



/-- Causal long division. At order `n` all terms in the sum have smaller indices. -/
def signedCoeff (g : PowerSeries K) (x : ℕ → K) (n : ℕ) : K :=
  (match n with
    | 0 => 1
    | i+1 => x (i+1) * signedCoeff g x i) -
  ∑ i ∈ (Finset.range n).attach, signedCoeff g x i.val * coeff (n-i.val) (double g)
termination_by n
decreasing_by
  · omega
  · exact Finset.mem_range.mp i.property

def signedSeries (g : PowerSeries K) (x : ℕ → K) := mk (signedCoeff g x)

theorem solves_iff {g z : PowerSeries K} {x : ℕ → K} (hg : constantCoeff g = 1) :
    Solves g x z ↔ ∀ n, coeff n z = coeff n (rhs x z) -
      ∑ i ∈ Finset.range n, coeff i z * coeff (n-i) (double g) := by
  rw [Solves, mul_comm, PowerSeries.ext_iff]
  apply forall_congr'
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Nat.sub_self, coeff_zero_eq_constantCoeff, double, constantCoeff_expand, hg, mul_one]
  simp only [eq_sub_iff_add_eq, add_comm]

theorem signedSeries_solves {g : PowerSeries K} (hg : constantCoeff g = 1) (x : ℕ → K) :
    Solves g x (signedSeries g x) := by
  rw [solves_iff hg]
  intro n
  simp only [signedSeries, coeff_mk]
  rw [signedCoeff.eq_def g x n, ← Finset.sum_attach (Finset.range n)
    (fun i => signedCoeff g x i * coeff (n-i) (double g))]
  cases n <;> simp only [rhs_zero, rhs_succ, coeff_mk]

theorem Solves.unique {g z v : PowerSeries K} {x : ℕ → K} (hz : Solves g x z)
    (hv : Solves g x v) (hg : constantCoeff g = 1) : z = v := by
  rw [solves_iff hg] at hz hv
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hz n, hv n]
    congr 1
    · cases n with
      | zero => rw [rhs_zero, rhs_zero]
      | succ n => rw [rhs_succ, rhs_succ, ih n (by omega)]
    · exact Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]

def prefixSign (x : ℕ → K) (n : ℕ) := ∏ i ∈ Finset.range n, x (i+1)

theorem prefixSign_succ (x : ℕ → K) (n : ℕ) : prefixSign x (n+1) = prefixSign x n * x (n+1) :=
  Finset.prod_range_succ _ _

theorem prefixSign_odd {x y : ℕ → K} {e : K} (hx : ∀ i, x (2*i+1) = e * (-1)^i)
    (hy : ∀ i, x (2*i) = y i) (m : ℕ) : prefixSign x (2*m+1) = q e m * prefixSign y m := by
  induction m with
  | zero => simp [prefixSign, q, hx 0]
  | succ m ih =>
    rw [prefixSign_succ, hx, show 2*(m+1) = 2*m+1+1 by omega, prefixSign_succ, ih,
      show 2*m+1+1 = 2*(m+1) by omega, hy, q, prefixSign_succ]
    ring

/-- The unsigned entry of the prefix recurrence. -/
def entry (g : PowerSeries K) (x : ℕ → K) (n : ℕ) := prefixSign x n * coeff n (signedSeries g x)

theorem decimation {g h : PowerSeries K} {x y : ℕ → K} {e : K}
    (hg : constantCoeff g = 1) (hh : constantCoeff h = 1)
    (hs : twist g * g = double (twist h)) (he : e^2 = 1)
    (hx : ∀ i, x (2*i+1) = e * (-1)^i) (hy : ∀ i, x (2*i) = y i) (m : ℕ) :
    entry g x (2*m+1) = entry h y m := by
  have hv := decimate_solution hs he (signedSeries_solves hg x) hx hy
  have hu := hv.unique (signedSeries_solves hh y) hh
  rw [entry, entry, ← hu, gauge, coeff_mk, oddPart, coeff_mk, prefixSign_odd hx hy]
  ring

end StrictStability.Fold

