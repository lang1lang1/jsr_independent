module

public import StrictStability.CompanionBoundsCoeff

@[expose] public section

/-! The companion perturbation and the interval estimate in the maximum row-sum norm. -/

noncomputable section
namespace StrictStability.Fold.Form
open Matrix Companion Finset
open scoped Matrix.Norms.Operator NNReal
variable {K : Type*} [NormedField K]

private theorem row_bound {d : ℕ} (M : Mat d K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ∑ j, ‖M i j‖ ≤ b) : ‖M‖ ≤ b := by
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ ((⟨b,hb⟩ : ℝ≥0) : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum]
  exact h i

private theorem entry_bound {d : ℕ} (M : Mat d K) (i j : Fin d) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  exact NNReal.coe_le_coe.mpr ((Finset.single_le_sum (f := fun k => ‖M i k‖₊)
    (fun k _ => bot_le) (mem_univ j)).trans (Finset.le_sup (f := fun k => ∑ l, ‖M k l‖₊) (mem_univ i)))

private theorem row_step (f : Form K) {r t : K} (hr : ‖r^2‖ ≤ 1/256) (ht : ‖t‖ = 1)
    (i j : Fin f.dim) :
    ‖(f.T r t - (Matrix.single 0 0 1 : Mat f.dim K)) i j‖ ≤
      ‖r‖ * (1 + (if j = 0 then 22 else 0) + (if j.val = 1 then 17 else 0)) := by
  let v : Vec f.dim K := Pi.single j 1
  let u := f.L *ᵥ v
  let d := fun k : Fin f.dim => atRow u (k.val+1) - f.a (r^2) k * u 0
  have hu₀ : u 0 = v 0 := by simp [u, L_apply, e]
  have hv (k : Fin f.dim) : ‖v k‖ ≤ 1 := by simp [v, Pi.single_apply]; split <;> simp
  have he (k : Fin f.dim) : ‖f.e k‖ ≤ 1 := by simp [e, Pi.single_apply]; split <;> simp
  have hb (k : Fin f.dim) : ‖f.b k - f.e k‖ ≤ 17 :=
    (norm_sub_le ..).trans (by unfold b; linarith [f.companion_b k.val, he k])
  have hv₀ : ‖v 0‖ ≤ if j = 0 then 1 else 0 := by
    by_cases h : j = 0
    · simp [h]; exact hv _
    · simp [v, h, Ne.symm h]
  have hd : ‖d i‖ ≤ 1 + (if j = 0 then 22 else 0) := by
    have hrow : ‖atRow u (i.val+1)‖ ≤ 1 + 17 * (if j = 0 then 1 else 0) := by
      unfold atRow
      split
      · rw [show u _ = _ from f.L_apply v _]
        refine (norm_add_le ..).trans (add_le_add (hv _) ?_)
        rw [norm_mul]
        exact mul_le_mul (hb _) hv₀ (norm_nonneg _) (by norm_num)
      · rw [norm_zero]; split <;> norm_num
    unfold d
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, hu₀]
    have hh := mul_le_mul (show ‖f.a (r^2) i‖ ≤ 5 from f.companion_a hr _) hv₀ (norm_nonneg _) (by norm_num)
    split_ifs at * <;> linarith
  have hd₀ : ‖d 0‖ ≤ if j.val = 1 then 1 else 0 := by
    simp only [d, companion_a_zero, zero_mul, sub_zero, Fin.val_zero, Nat.zero_add, atRow]
    split
    · rename_i hi
      let k : Fin f.dim := ⟨1,hi⟩
      have hk : k ≠ 0 := by intro h; have := congrArg Fin.val h; simp [k] at this
      have hk' : f.b k = 0 := f.companion_b_one
      have he' : f.e k = 0 := by simp [e, hk]
      change ‖u k‖ ≤ _
      rw [show u k = _ from f.L_apply v k, hk', he', sub_self, zero_mul, add_zero]
      by_cases hj : j.val = 1
      · rw [ite_eq_left hj]; exact hv _
      · have hne : k ≠ j := fun h => hj (by rw [← h])
        simp [v, hne, hj]
    · rw [norm_zero]; split <;> norm_num
  have hs : (Matrix.single 0 0 1 : Mat f.dim K) i j = f.e i * u 0 := by
    rw [hu₀, Matrix.single_apply]
    by_cases h : i = 0 <;> simp [e, v, Pi.single_apply, h, eq_comm]
  have hall : (f.T r t - (Matrix.single 0 0 1 : Mat f.dim K)) i j = t*r*(d i - (f.b i - f.e i)*d 0) := by
    have hh : f.T r t i j = (f.T r t *ᵥ v) i := by rw [show v = Pi.single j (1:K) from rfl, mulVec_single_one]; rfl
    rw [Matrix.sub_apply, hs, hh, T, ← mulVec_mulVec, ← mulVec_mulVec, Linv_apply, step_apply, step_apply, f.b_zero]
    unfold d u
    ring
  rw [hall, norm_mul, norm_mul, ht, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le ..).trans (add_le_add hd ?_)
  rw [norm_mul]
  refine (mul_le_mul (hb _) hd₀ (norm_nonneg _) (by norm_num)).trans ?_
  split <;> norm_num

theorem T_perturbation (f : Form K) {r t : K} (hr : ‖r^2‖ ≤ 1/256) (ht : ‖t‖ = 1) :
    ‖f.T r t - Matrix.single 0 0 1‖ ≤ 100 * ‖r‖ := by
  apply row_bound _ (by positivity)
  intro i
  apply (Finset.sum_le_sum (fun j _ => f.row_step hr ht i j)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin f.dim, if j.val = 1 then (17:ℝ) else 0) ≤ 17 := by
    have hd : 1 < f.dim := by cases f <;> simp [dim]
    let k : Fin f.dim := ⟨1, hd⟩
    have he (j : Fin f.dim) : j.val = 1 ↔ j = k := by rw [Fin.ext_iff]
    simp [he]
  have hd : (f.dim : ℝ) ≤ 21 := by exact_mod_cast f.dim_le
  rw [mul_comm (100:ℝ) ‖r‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ite_true]
  linarith

theorem T_entry_deviation (f : Form K) {r t : K} (hr : ‖r^2‖ ≤ 1/256) (ht : ‖t‖ = 1)
    (i j : Fin f.dim) : ‖f.T r t i j - (Matrix.single 0 0 1 : Mat f.dim K) i j‖ ≤ 100 * ‖r‖ :=
  (entry_bound _ i j).trans (f.T_perturbation hr ht)

private theorem left_ratio (f : Form K) {r : K} (hr : ‖r‖ ≤ 1/2^100)
    (x : Signs) (a : ℤ) (n : ℕ) :
    ‖read f (r^2) x (a+1) n‖ ≤ 2*‖read f (r^2) x a (n+1)‖ := by
  have hs : ‖r^2‖ ≤ 1/256 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  rw [read_reverse f r x (a+1) n, read_reverse f r x a (n+1),
    show a+(↑(n+1) : ℤ)+1 = a+1+n+1 by omega]
  let y := fun k => x (a+1+n+1-k)
  have h := (consecutive_bound (norm_nonneg _) hs (f.kernel_constant _)
    (f.coeff_kernel hs) (norm_letters y 0) n).2
  have he (k : ℕ) : ‖read f (r^2) y 0 k‖ =
      ‖PowerSeries.coeff k (signedSeries (f.kernel (r^2)) (letters y 0))‖ := by
    simp [read, entry, prefixSign, norm_prod]
  rw [← he, ← he] at h
  change ‖read f _ y _ _‖ ≤ 2*‖read f _ y _ _‖
  nlinarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_right hs (norm_nonneg (read f (r^2) y 0 n))]

private theorem noninitial_column (f : Form K) {r : K} (hr : ‖r‖ ≤ 1/2^100)
    (x : Signs) (a : ℤ) (n : ℕ) (i j : Fin f.dim) (hj : j ≠ 0) :
    ‖f.Tprod r (letters x a) (n+1) i j‖ ≤ ‖read f (r^2) x a (n+1)‖/21 := by
  have hprod : f.Tprod r (letters x a) (n+1) = f.Tprod r (letters x (a+1)) n * f.T r (letters x a 1) := by
    rw [Tprod, List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, List.map_map, Tprod]
    congr 4
    funext l
    simp only [Function.comp_apply, letters]
    rw [show a+↑(l.succ+1) = a+1+↑(l+1) by omega]
  have hs : ‖r^2‖ ≤ 1/256 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  have he (l : Fin f.dim) : ‖f.T r (letters x a 1) l j‖ ≤ 1/1000 := by
    have h := f.T_entry_deviation hs (norm_letters x a 1) l j
    simp [Ne.symm hj] at h
    linarith
  let c := ‖read f (r^2) x a (n+1)‖
  have hc : 0 ≤ c := norm_nonneg _
  rw [hprod, Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g := fun _ => 2*c*(1/1000)) (fun l _ => ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul ((f.Tprod_max hr x (a+1) n i l).trans (f.left_ratio hr _ _ _))
      (he l) (norm_nonneg _) (by positivity)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : (f.dim : ℝ) ≤ 21 := by exact_mod_cast f.dim_le
    change _ ≤ c/21
    nlinarith

/-- The maximum absolute row sum lies between the distinguished entry and twice its modulus. -/
theorem fold_norm (f : Form K) {r : K} (hr : ‖r‖ ≤ 1/2^100) (x : Signs) (a : ℤ) (n : ℕ) :
    ‖read f (r^2) x a n‖ ≤ ‖f.Tprod r (letters x a) n‖ ∧
    ‖f.Tprod r (letters x a) n‖ ≤ 2 * ‖read f (r^2) x a n‖ := by
  constructor
  · have h := entry_bound (f.Tprod r (letters x a) n) 0 0
    rw [Tprod_entry _ _ (sq_letters x a)] at h
    exact h
  cases n with
  | zero => simp [Tprod]
  | succ n =>
    let c := ‖read f (r^2) x a (n+1)‖
    have hc : 0 ≤ c := norm_nonneg _
    apply row_bound _ (by positivity)
    intro i
    refine (sum_le_sum (g := fun j => (if j = 0 then c else 0) + c/21) (fun j _ => ?_)).trans ?_
    · split
      · exact (f.Tprod_max hr x a (n+1) i j).trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add]; apply f.noninitial_column hr; assumption
    · rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd : (f.dim : ℝ) ≤ 21 := by exact_mod_cast f.dim_le
      change _ ≤ 2*c
      nlinarith

end StrictStability.Fold.Form



