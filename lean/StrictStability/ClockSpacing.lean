module

public import StrictStability.ClockBounds
public import StrictStability.Recurrence

@[expose] public section

/-! Repeated clock losses and the arithmetic progression of marks. -/

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Clock

/-- Consecutive marked sites of a two-sided output. -/
def Gap (x : ℤ → Bool) (i j : ℤ) : Prop :=
  i < j ∧ x i = true ∧ x j = true ∧ ∀ k, i < k → k < j → x k = false

private theorem block_zero {x : ℤ → Bool} {i : ℤ} {n : ℕ}
    (h : ∀ j, i ≤ j → j < i + n → x j = false) :
    block x i n = List.replicate n false := by
  rw [block, ← List.ofFn_const]
  congr 1
  funext j
  exact h _ (by omega) (by omega)

private theorem block_one (x : ℤ → Bool) (i : ℤ) : block x i 1 = [x i] := by
  simp [block, List.ofFn_succ]

/-- Removing one entire gap from a word introduces exactly its readout. -/
theorem gap_product {x : ℤ → Bool} {i j : ℤ} (h : Gap x i j) (t : ℝ) :
    product t (block x i ((j-i).toNat + 1)) = readout t (j-i).toNat • product t [true] := by
  obtain ⟨hij, hi, hj, hmid⟩ := h
  let d := (j-i-1).toNat
  have hd : (j-i).toNat = d + 1 := by unfold d; omega
  have he : i + ↑(d + 1 : ℕ) = j := by omega
  have hz : block x (i + ↑(1 : ℕ)) d = List.replicate d false :=
    block_zero (fun k hk hk' => hmid k (by omega) (by omega))
  rw [hd, block_add, he, block_one, hj]
  rw [show block x i (d + 1) = [true] ++ List.replicate d false by
    rw [Nat.add_comm, block_add, block_one, hi, hz]]
  rw [product_append, product_append, product_singleton, product_unmarked]
  change P * M t * (M t ^ d * (P * M t)) = _ • (P * M t)
  rw [← mul_assoc, mul_assoc P (M t), ← pow_succ', ← mul_assoc, reset, Matrix.smul_mul]

/-- Select `k` disjoint occurrences, then shorten them independently. -/
theorem recurring_loss {x : ℤ → Bool} (hr : UniformlyRecurrent x) {i j : ℤ}
    (hg : Gap x i j) (t : ℝ) (k : ℕ) :
    ∃ (n : ℕ) (w : List Bool),
      product t (block x i n) = readout t (j-i).toNat ^ k • product t w := by
  induction k with
  | zero => exact ⟨0, block x i 0, by simp⟩
  | succ k ih =>
    obtain ⟨n, w, hw⟩ := ih
    obtain ⟨p, hp, hblock⟩ := hr.recurrent i ((j-i).toNat + 1) (i + n)
    let m := (p - (i + n)).toNat
    have he : i + ↑(n+m) = p := by unfold m; omega
    refine ⟨n + m + ((j-i).toNat + 1), w ++ block x (i+n) m ++ [true], ?_⟩
    rw [block_add, he, hblock, block_add, product_append, gap_product hg,
      product_append, hw, product_append, product_append, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']

/-- Every gap in an extremal recurrent output must have loss zero. -/
theorem gap_readout {t ε : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (hε : 0 < ε)
    {x : ℤ → Bool} (hr : UniformlyRecurrent x)
    (hl : ∀ i n, ε ≤ ‖product t (block x i n)‖) {i j : ℤ} (hg : Gap x i j) :
    readout t (j-i).toNat = 1 := by
  have hij := hg.1
  obtain ⟨hr0, hr1⟩ := readout_range ht hu (show 0 < (j-i).toNat by omega)
  by_contra hn
  obtain ⟨C, _, hc⟩ := products_bounded
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (lt_of_le_of_ne hr1 hn)).mul_const C
  rw [zero_mul] at h
  obtain ⟨k, hk⟩ := (h.eventually_lt_const hε).exists
  obtain ⟨n, w, hw⟩ := recurring_loss hr hg t k
  have he := hl i n
  rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)] at he
  exact hk.not_ge (he.trans (mul_le_mul_of_nonneg_left (hc t ht hu w) (pow_nonneg hr0 _)))

/-- Unmarked runs have bounded length for a positive parameter. -/
theorem bounded_runs {t ε : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) (hε : 0 < ε)
    {x : ℤ → Bool} (hl : ∀ i n, ε ≤ ‖product t (block x i n)‖) :
    ∃ N : ℕ, ∀ i : ℤ, ∃ j, i ≤ j ∧ j < i + N ∧ x j = true := by
  have h := (power_decay ht hu).norm
  rw [norm_zero] at h
  obtain ⟨N, hN⟩ := (h.eventually_lt_const hε).exists
  refine ⟨N, fun i => ?_⟩
  by_contra! hn
  have hz : block x i N = List.replicate N false :=
    block_zero fun j hj hj' => Bool.eq_false_iff.mpr (hn j hj hj')
  have he := hl i N
  rw [hz, product_unmarked] at he
  exact hN.not_ge he

private theorem next_gap {x : ℤ → Bool} {N : ℕ}
    (hb : ∀ i : ℤ, ∃ j, i ≤ j ∧ j < i + N ∧ x j = true) {i : ℤ} (hi : x i = true) :
    ∃ j, Gap x i j := by
  obtain ⟨a, ha, _, hxa⟩ := hb (i+1)
  obtain ⟨j, ⟨hj, hxj⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun j => i < j ∧ x j = true)
    ⟨i, fun _ h => h.1.le⟩ ⟨a, by omega, hxa⟩
  exact ⟨j, hj, hi, hxj, fun k hk hk' => Bool.eq_false_iff.mpr fun h =>
    hk'.not_ge (hmin k ⟨hk, h⟩)⟩

private theorem prev_gap {x : ℤ → Bool} {N : ℕ}
    (hb : ∀ i : ℤ, ∃ j, i ≤ j ∧ j < i + N ∧ x j = true) {i : ℤ} (hi : x i = true) :
    ∃ j, Gap x j i := by
  obtain ⟨a, _, ha, hxa⟩ := hb (i-N)
  obtain ⟨j, ⟨hj, hxj⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => j < i ∧ x j = true)
    ⟨i, fun _ h => h.1.le⟩ ⟨a, by omega, hxa⟩
  exact ⟨j, hj, hxj, hi, fun k hk hk' => Bool.eq_false_iff.mpr fun h =>
    hk.not_ge (hmax k ⟨hk', h⟩)⟩

/-- The marked sites are one full residue class. -/
theorem spacing {t ε : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) (hε : 0 < ε)
    {x : ℤ → Bool} (hr : UniformlyRecurrent x) (hl : ∀ i n, ε ≤ ‖product t (block x i n)‖) :
    ∃ (m : ℕ) (a : ℤ), 0 < m ∧ t = (1/2 : ℝ)^m ∧ ∀ i, x i = true ↔ (m : ℤ) ∣ i - a := by
  obtain ⟨N, hb⟩ := bounded_runs ht hu hε hl
  obtain ⟨a, _, _, ha⟩ := hb 0
  obtain ⟨b, hab⟩ := next_gap hb ha
  let m := (b-a).toNat
  have hm : 0 < m := by have := hab.1; unfold m; omega
  have htime : ∀ {i j}, Gap x i j → t = (1/2 : ℝ)^(j-i).toNat := by
    intro i j hg
    have := hg.1
    exact (readout_eq_one_iff ht.le hu (by omega)).mp (gap_readout ht.le hu hε hr hl hg)
  have ht' : t = (1/2 : ℝ)^m := htime hab
  have he : ∀ {i j}, Gap x i j → j = i + m := by
    intro i j hg
    have hij := hg.1
    have heq : (j-i).toNat = m := (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num)).injective ((htime hg).symm.trans ht')
    omega
  have hf : ∀ {i}, x i = true → Gap x i (i + m) := by
    intro i hi
    obtain ⟨j, hj⟩ := next_gap hb hi
    rwa [← he hj]
  have hclass : ∀ q : ℤ, x (a + m * q) = true := by
    intro q
    induction q using Int.induction_on with
    | zero => simpa using ha
    | succ q ih =>
      rw [mul_add, mul_one, ← add_assoc]
      exact (hf ih).2.2.1
    | pred q ih =>
      obtain ⟨j, hj⟩ := prev_gap hb ih
      have := he hj
      rw [mul_sub, mul_one, ← add_sub_assoc, show a + m * (-(q : ℤ)) - m = j by omega]
      exact hj.2.1
  refine ⟨m, a, hm, ht', fun i => ⟨fun hi => ?_, ?_⟩⟩
  · have hm' : 0 < (m : ℤ) := by omega
    have h0 := Int.emod_nonneg (i-a) hm'.ne'
    have h1 := Int.emod_lt_of_pos (i-a) hm'
    have heq := Int.emod_add_mul_ediv (i-a) m
    apply Int.dvd_of_emod_eq_zero
    by_contra hne
    have hbad := (hf (hclass ((i-a)/m))).2.2.2 i (by omega) (by omega)
    simp [hi] at hbad
  · rintro ⟨q, hq⟩
    rw [show i = a + m*q by omega]
    exact hclass q

end StrictStability.Clock
