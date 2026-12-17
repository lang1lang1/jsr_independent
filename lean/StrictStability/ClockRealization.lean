module

public import StrictStability.ClockSpacing
public import StrictStability.Weighted

@[expose] public section

/-! Realization of clock witnesses and identification of the threshold from the spacing. -/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Clock

/-- A full return at the matched parameter fixes the image of the reset. -/
theorem return_fixes {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) {m : ℕ} (hm : 0 < m)
    (he : t = (1/2 : ℝ)^m) (k : ℕ) : (P * M t ^ m) ^ k * P = P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, reset, (readout_eq_one_iff ht hu hm).mpr he, one_smul]

theorem return_lower {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) {m : ℕ} (hm : 0 < m)
    (he : t = (1/2 : ℝ)^m) (k : ℕ) : 1 ≤ ‖(P * M t ^ m) ^ k‖ := by
  have hp : 0 < ‖P‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have h := congrArg (fun A : Mat => A 0 0) hz
    norm_num [P, u, ell] at h
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [one_mul]
  have h := norm_mul_le ((P * M t ^ m) ^ k) P
  rwa [return_fixes ht hu hm he] at h

private theorem period_product {x : ℤ → Bool} {m : ℕ} {a i : ℤ} (hm : 0 < m)
    (hx : ∀ j, x j = true ↔ (m : ℤ) ∣ j-a) (hi : x i = true) (t : ℝ) :
    product t (block x (i+1) m) = P * M t ^ m := by
  have hd := (hx i).mp hi
  have hl : x (i+m) = true := (hx _).mpr (by rw [add_sub_right_comm]; exact dvd_add hd (dvd_refl _))
  have hz : block x (i+1) (m-1) = List.replicate (m-1) false := by
    unfold block
    rw [← List.ofFn_const]
    congr 1
    funext j
    apply Bool.eq_false_iff.mpr
    intro h
    have hj := dvd_sub ((hx _).mp h) hd
    have := Int.le_of_dvd (by omega) hj
    omega
  have h1 : block x (i+m) 1 = [true] := by simp [block, List.ofFn_succ, hl]
  conv => lhs; rw [← Nat.sub_add_cancel hm, block_add]
  rw [show i+1+↑(m-1 : ℕ) = i+m by omega, h1, hz, product_append, product_unmarked,
    product_singleton]
  change P * M t * M t ^ (m-1) = _
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]

theorem periods_product {x : ℤ → Bool} {m : ℕ} {a i : ℤ} (hm : 0 < m)
    (hx : ∀ j, x j = true ↔ (m : ℤ) ∣ j-a) (hi : x i = true) (t : ℝ) (k : ℕ) :
    product t (block x (i+1) (m*k)) = (P * M t ^ m) ^ k := by
  induction k with
  | zero => simp [block, product]
  | succ k ih =>
    have hj : x (i + ↑(m*k)) = true := by
      rw [hx, add_sub_right_comm, Nat.cast_mul]
      exact dvd_add ((hx i).mp hi) (dvd_mul_right _ _)
    rw [Nat.mul_succ, block_add, product_append, ih, add_right_comm i,
      period_product hm hx hj, pow_succ']

/-- Every factor can be extended on both sides to complete periods. -/
theorem spacing_extremal {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) {x : ℤ → Bool}
    {m : ℕ} {a : ℤ} (hm : 0 < m) (he : t = (1/2 : ℝ)^m)
    (hx : ∀ j, x j = true ↔ (m : ℤ) ∣ j-a) : Extremal (fun mark => edge mark t) x := by
  obtain ⟨C, hC, hc⟩ := products_bounded
  have hc0 := lt_of_lt_of_le zero_lt_one hC
  refine ⟨1 / C ^ 2, by positivity, fun i n => ?_⟩
  let d := ((i-1-a) % m).toNat
  let p := i-1-d
  have hp : x p = true := by
    rw [hx]
    unfold p d
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (m : ℤ) ≠ 0))]
    exact ⟨(i-1-a)/m, by have := Int.emod_add_mul_ediv (i-1-a) m; omega⟩
  let k := d + n
  have hk : d + n ≤ m*k := Nat.le_mul_of_pos_left k hm
  let e := m*k - (d+n)
  apply factor_lower (fun mark => edge mark t) hc0 (hc t ht hu)
    (block x (p+1) d) (block x i n) (block x (i+n) e)
  have h : block x (p+1) (m*k) = block x (p+1) d ++ block x i n ++ block x (i+n) e := by
    have ha : p + 1 + d = i := by unfold p; omega
    have hb : p + 1 + ↑(d+n) = i+n := by omega
    conv => lhs; rw [show m*k = d+n+e by unfold e; omega, block_add, hb, block_add, ha]
  rw [← h]
  change 1 ≤ ‖product t _‖
  rw [periods_product hm hx hp]
  exact return_lower ht hu hm he k

theorem zero_extremal : Extremal (fun mark => edge mark 0) (fun _ => false) := by
  refine ⟨1, zero_lt_one, fun i n => ?_⟩
  change 1 ≤ ‖product 0 _‖
  rw [block, List.ofFn_const, product_unmarked]
  apply le_trans _ (entry_norm_le _ 0 0)
  simp [power_formula, powers, b]

/-- A progression with positive step contains a site beyond any finite prefix. -/
private theorem late_site (a K : ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ i, K ≤ i ∧ (m : ℤ) ∣ i-a := by
  let r := (K-a) % m
  have hr : r < m := Int.emod_lt_of_pos _ (by omega)
  refine ⟨K - r + m, by omega, (K-a)/m + 1, ?_⟩
  rw [mul_add, mul_one]
  have : r + (m : ℤ) * ((K-a)/m) = K-a := Int.emod_add_mul_ediv _ _
  omega

/-- Agreement on a right-hand tail already determines the step of a progression. -/
theorem progression_step {a b K : ℤ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ i ≥ K, ((m : ℤ) ∣ i-a ↔ (n : ℤ) ∣ i-b)) : m = n := by
  have aux : ∀ (a b : ℤ) (m n : ℕ), 0 < m →
      (∀ i ≥ K, (m : ℤ) ∣ i-a → (n : ℤ) ∣ i-b) → n ≤ m := by
    intro a b m n hpos he
    obtain ⟨i, hi, hd⟩ := late_site a K hpos
    have hd' : (m : ℤ) ∣ i+m-a := by rw [add_sub_right_comm]; exact dvd_add hd (dvd_refl _)
    have hs := dvd_sub (he (i+m) (by omega) hd') (he i hi hd)
    have := Int.le_of_dvd (by omega) hs
    omega
  exact le_antisymm (aux b a n m hn fun i hi => (h i hi).mpr)
    (aux a b m n hm fun i hi => (h i hi).mp)

/-- The singular site in a reader output is immaterial. -/
def ReaderMarks (S : ℕ → Prop) (x : ℤ → Bool) : Prop :=
  (∃ K : ℤ, ∀ i ≥ K, x i = false) ∨
    ∃ (n : ℕ) (a K : ℤ), 0 < n ∧ S n ∧ ∀ i ≥ K, x i = true ↔ ((4^n : ℕ) : ℤ) ∣ i-a

theorem threshold_of_extremal {S : ℕ → Prop} {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2)
    {x : ℤ → Bool} (hr : UniformlyRecurrent x) (hm : ReaderMarks S x)
    (hl : Extremal (fun mark => edge mark t) x) : ∃ n : ℕ, 0 < n ∧ S n ∧ t = (1/2 : ℝ)^(4^n : ℕ) := by
  obtain ⟨ε, hε, hl⟩ := hl
  obtain ⟨m, a, hpos, ht', hx⟩ := spacing ht hu hε hr hl
  rcases hm with ⟨K, hk⟩ | ⟨n, b, K, hn, hs, hk⟩
  · obtain ⟨i, hi, hd⟩ := late_site a K hpos
    have := (hx i).mpr hd
    simp [hk i hi] at this
  · have he : m = 4^n := progression_step hpos (by positivity) (a := a) (b := b) (K := K)
      fun i hi => (hx i).symm.trans (hk i hi)
    exact ⟨n, hn, hs, he ▸ ht'⟩

end StrictStability.Clock
