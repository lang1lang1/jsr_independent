module

public import StrictStability.FoldFaults

@[expose] public section

/-! An all-scale finite-interval argument for the remainder after degree four. -/

noncomputable section
namespace StrictStability.Fold.Loss

abbrev IntervalValue := Signs → ℤ → ℕ → ℝ

def layer (pos : Bool) (s : ℝ) (x : Signs) (a : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n-7), P pos (forward x (a+1)) s i

def higher (pos : Bool) (s : ℝ) (x : Signs) (a : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n-7), (s^3 * coeff3 pos (forward x (a+1)) i +
    s^4 * coeff4 pos (forward x (a+1)) i)

private theorem bound_V : ∀ pos a b c d e : Bool, |potential pos a b c d e| ≤ 198 := by decide +kernel
private theorem bound_U : ∀ pos a b c : Bool, |cubicPotential pos a b c| ≤ 42 := by decide +kernel

theorem bound_vertex (pos : Bool) (x : Word) (i : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    |s^3 * U pos x i + s^4 * V pos x i| ≤ 240*s^3 := by
  have hu : |(U pos x i : ℝ)| ≤ 42 := by exact_mod_cast (show |U pos x i| ≤ 42 from bound_U _ _ _ _)
  have hv : |(V pos x i : ℝ)| ≤ 198 := by exact_mod_cast (show |V pos x i| ≤ 198 from bound_V _ _ _ _ _ _)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s^3), abs_of_nonneg (by positivity : 0 ≤ s^4)]
  linear_combination s^3 * hu + s^4 * hv + 198*s^3 * hs'

theorem bound_correction (pos : Bool) (x : Word) (i : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    |correction pos x s i| ≤ 270 := by
  have hb : ∀ a b c d e : Bool,
      0 ≤ bit e + 2*(bit a*bit b + 2*(bit b*bit c) + 3*(bit c*bit d) + 4*(bit d*bit e)) ∧
      5*bit e + 2*(bit a*bit b + 2*(bit b*bit c) + 3*(bit c*bit d) + 4*(bit d*bit e)) ≤ 25 := by decide +kernel
  have hw : |W pos x i| ≤ 30 := by
    have h := (hb (d x i) (d x (i+1)) (d x (i+2)) (d x (i+3)) (d x (i+4)))
    have h₁ : 0 ≤ (bit (d x (i+4)) : ℝ) + 2*((pairs x i : ℝ) + 2*pairs x (i+1) +
        3*pairs x (i+2) + 4*pairs x (i+3)) := by exact_mod_cast h.1
    have h₂ : 5*(bit (d x (i+4)) : ℝ) + 2*((pairs x i : ℝ) + 2*pairs x (i+1) +
        3*pairs x (i+2) + 4*pairs x (i+3)) ≤ 25 := by exact_mod_cast h.2
    have he : 0 ≤ (bit (d x (i+4)) : ℝ) := by unfold bit; split <;> norm_num
    cases pos <;> rw [W, c, abs_le] <;> norm_num <;> constructor <;> linarith
  rw [correction, add_assoc]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s^2)]
  have hv := bound_vertex pos x i hs hs'
  linarith [mul_le_mul (pow_le_one₀ hs hs' (n := 2)) hw (abs_nonneg _) zero_le_one,
    pow_le_one₀ hs hs' (n := 3)]

theorem layer_bound (pos : Bool) (x : Signs) (a : ℤ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1/2^200) : 2*s^4*numFaults x a n - 540 ≤ layer pos s x a n := by
  let y := forward x (a+1)
  have h := interval_bound pos (forward x (a+1)) hs hs' (n-7)
  rw [sum_faults] at h
  have h₀ := abs_le.mp (bound_correction pos y 0 hs (by linarith))
  have h₁ := abs_le.mp (bound_correction pos y (n-7) hs (by linarith))
  unfold layer
  unfold y at *
  linarith

theorem sparse_higher (pos : Bool) {x : Signs} {a : ℤ} {n : ℕ} (hsp : Sparse x a n)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2^200) :
    2*s^4*numFaults x a n - 480*s^3 ≤ higher pos s x a n := by
  let y := forward x (a+1)
  let v := fun i => s^3 * U pos y i + s^4 * V pos y i
  have hp (j : ℕ) (hj : j+4 ≤ n) : pairs y j = 0 := by
    have hn := hsp (a+1+j) (by omega) (by omega)
    simp only [hit] at hn
    simp only [pairs, bit, d, y, forward, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, beq_iff_eq]
    split_ifs <;> simp
    apply hn
    simp only [add_assoc] at *
    exact ⟨by assumption, by assumption⟩
  have hlocal (i : ℕ) (hi : i ∈ Finset.range (n-7)) :
      v (i+1)-v i + 2*s^4*defect y i ≤ s^3*coeff3 pos y i + s^4*coeff4 pos y i := by
    have hi' := Finset.mem_range.mp hi
    have he : count y i = pairs y i + pairs y (i+1) + pairs y (i+2) +
      pairs y (i+3) + pairs y (i+4) := rfl
    rw [hp i (by omega), hp (i+1) (by omega), hp (i+2) (by omega), hp (i+3) (by omega), hp (i+4) (by omega)] at he
    have h := local_bound pos y hs hs' i
    rw [P, polynomial, finite_second, he, correction, correction] at h
    unfold v
    push_cast at h
    linarith
  have h := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.mul_sum, ← Int.cast_sum] at h
  have he : ((∑ i ∈ Finset.range (n-7), defect y i : ℤ) : ℝ) = numFaults x a n := sum_faults x a n
  rw [he] at h
  have hb (i : ℕ) : |v i| ≤ 240*s^3 := bound_vertex pos y i hs (by linarith)
  change _ ≤ ∑ i ∈ Finset.range (n-7), (s^3*coeff3 pos y i + s^4*coeff4 pos y i)
  linarith [(abs_le.mp (hb 0)).2, (abs_le.mp (hb (n-7))).1]

end StrictStability.Fold.Loss
