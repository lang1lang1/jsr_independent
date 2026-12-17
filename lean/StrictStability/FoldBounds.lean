module

public import StrictStability.Fold

@[expose] public section

/-! Comparison of companion products with their distinguished entry. -/

noncomputable section
namespace StrictStability.Fold.Form
open PowerSeries Matrix Companion
variable {K : Type*} [NormedField K]

theorem dim_le (f : Form K) : f.dim ≤ 21 := by cases f <;> simp [dim]

private theorem coeff_double_bound {g : PowerSeries K} (hg : Close g (1/2)) (n : ℕ)
    (hn : n ≤ 21) : ‖coeff n (double g)‖ ≤ 2^41 := by
  by_cases hd : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [double, coeff_expand_mul]
    have h : Major g (1/2+1) := by simpa using (Major.add hg Major.one)
    have hp : (16:ℝ)^m ≤ 16^10 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [h.coeff_bound m]
  · rw [double, coeff_expand_of_not_dvd _ _ _ hd, norm_zero]; positivity

theorem norm_a (f : Form K) {s : K} (hs : ‖s‖ ≤ 1/256) (i : Fin f.dim) : ‖f.a s i‖ ≤ 2^41 := by
  have he : (f.P s : PowerSeries K) = double (f.num (C s) X) := by
    let φ : PowerSeries K →+* PowerSeries K := (expand 2 (by decide)).toRingHom
    have hφ : ∀ k : K, φ (C k) = C k := fun _ => expand_C _ _ _
    have hX : φ X = X^2 := expand_X _ _
    change _ = φ _
    rw [map_num _ _ hφ, hφ, hX, ← Polynomial.eval₂_C_X_eq_coe]
    cases f <;> simp [P, num, A, W, signedNum, positiveNum, Polynomial.eval₂_pow]
  rw [a, ← Polynomial.coeff_coe, he]
  exact coeff_double_bound (num_close f hs) _ (i.isLt.trans_le f.dim_le)

theorem norm_b (f : Form K) (i : Fin f.dim) : ‖f.b i‖ ≤ 2^41 := by
  have he : (f.Q : PowerSeries K) = double (f.den X) := by
    let φ : PowerSeries K →+* PowerSeries K := (expand 2 (by decide)).toRingHom
    have hφ : ∀ k : K, φ (C k) = C k := fun _ => expand_C _ _ _
    have hX : φ X = X^2 := expand_X _ _
    change _ = φ _
    rw [map_den _ _ hφ, hX, ← Polynomial.eval₂_C_X_eq_coe]
    cases f <;> simp [Q, den, A, W, signedDen, H11, Polynomial.eval₂_pow]
  rw [b, ← Polynomial.coeff_coe, he]
  exact coeff_double_bound f.den_close _ (i.isLt.le.trans f.dim_le)

theorem Linv_apply (f : Form K) (v : Vec f.dim K) (i : Fin f.dim) :
    (f.Linv *ᵥ v) i = v i - (f.b i - f.e i) * v 0 := by
  rw [Linv, sub_mulVec, one_mulVec, shear, vecMulVec_mulVec]
  simp [e, mul_comm]

theorem L_apply (f : Form K) (v : Vec f.dim K) (i : Fin f.dim) :
    (f.L *ᵥ v) i = v i + (f.b i - f.e i) * v 0 := by
  rw [L, add_mulVec, one_mulVec, shear, vecMulVec_mulVec]
  simp [e, mul_comm]

theorem T_off (f : Form K) {r t : K} (hr : ‖r‖ ≤ 1/2^100) (ht : ‖t‖ = 1)
    (i j : Fin f.dim) (h : i ≠ 0 ∨ j ≠ 0) : ‖f.T r t i j‖ ≤ 1/128 := by
  have hs : ‖r^2‖ ≤ 1/256 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  let v : Vec f.dim K := Pi.single j 1
  let u := f.L *ᵥ v
  have hsingle (k : Fin f.dim) : ‖v k‖ ≤ 1 := by simp [v, Pi.single_apply]; split <;> simp
  have he (k : Fin f.dim) : ‖f.e k‖ ≤ 1 := by simp [e, Pi.single_apply]; split <;> simp
  have hb (k : Fin f.dim) : ‖f.b k - f.e k‖ ≤ 2^42 := by
    exact (norm_sub_le ..).trans (by linarith [f.norm_b k, he k])
  have hu₀ : u 0 = v 0 := by simp [u, L_apply, e]
  have hu (k : Fin f.dim) : ‖u k‖ ≤ 2^43 := by
    rw [show u k = _ from f.L_apply v k]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    linarith [hsingle k, mul_le_mul (hb k) (hsingle 0) (norm_nonneg _) (by positivity)]
  let d := fun k : Fin f.dim => t*r*(atRow u (k.val+1) - f.a (r^2) k * u 0)
  have hd (k : Fin f.dim) : ‖d k‖ ≤ 1/2^56 := by
    have ha : ‖atRow u (k.val+1)‖ ≤ 2^43 := by unfold atRow; split; exact hu _; simp
    have hsum : ‖atRow u (k.val+1) - f.a (r^2) k * u 0‖ ≤ 2^44 := by
      refine (norm_sub_le ..).trans ?_
      rw [norm_mul, hu₀]
      linarith [mul_le_mul (f.norm_a hs k) (hsingle 0) (norm_nonneg _) (by positivity)]
    unfold d
    rw [norm_mul, norm_mul, ht, one_mul]
    exact (mul_le_mul hr hsum (norm_nonneg _) (by positivity)).trans (by norm_num)
  have hz : f.e i * u 0 = 0 := by
    rw [hu₀]; rcases h with hi | hj
    · simp [e, hi]
    · simp [v, Ne.symm hj]
  have hall : f.T r t i j = d i - (f.b i - f.e i)*d 0 := by
    have hh : f.T r t i j = (f.T r t *ᵥ v) i := by rw [show v = Pi.single j (1:K) from rfl, mulVec_single_one]; rfl
    rw [hh, T, ← mulVec_mulVec, ← mulVec_mulVec, Linv_apply, step_apply, step_apply, f.b_zero]
    unfold d
    unfold u at *
    linear_combination hz
  rw [hall]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul (f.b i - f.e i)]
  linarith [hd i, mul_le_mul (hb i) (hd 0) (norm_nonneg _) (by positivity)]


private theorem ratio_bound (f : Form K) {r : K} (hr : ‖r‖ ≤ 1/2^100)
    (x : Signs) (i : ℤ) (n : ℕ) :
    ‖read f (r^2) x i n‖ ≤ 2*‖read f (r^2) x i (n+1)‖ := by
  have hs : ‖r^2‖ ≤ 1/256 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  have h := (consecutive_bound (norm_nonneg _) hs (f.kernel_constant _)
    (f.coeff_kernel hs) (norm_letters x i) n).2
  have he (k : ℕ) : ‖read f (r^2) x i k‖ = ‖coeff k (signedSeries (f.kernel (r^2)) (letters x i))‖ := by
    simp [read, entry, prefixSign, norm_prod]
  rw [← he, ← he] at h
  nlinarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_right hs (norm_nonneg (read f (r^2) x i n))]

private theorem drop_first (f : Form K) (r : K) (x : Signs) (i : ℤ) (n : ℕ) :
    f.Tprod r (letters x i) (n+1) = f.Tprod r (letters x (i+1)) n * f.T r (letters x i 1) := by
  rw [Tprod, List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, List.map_map, Tprod]
  congr 4
  funext j
  simp only [Function.comp_apply, letters]
  rw [show i+↑(j.succ+1) = i+1+↑(j+1) by omega]

private theorem sum_bound (f : Form K) (u : Vec f.dim K) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ k, ‖u k‖ ≤ c/64) : ‖∑ k, u k‖ ≤ c := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := Finset.univ) (fun k _ => hu k)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hd : (f.dim : ℝ) ≤ 21 := by exact_mod_cast f.dim_le
  nlinarith

/-- For the manuscript parameters, the distinguished entry realizes the largest
entry norm in every product, including products of arbitrary sign sequences. -/
theorem Tprod_max (f : Form K) {r : K} (hr : ‖r‖ ≤ 1/2^100) (x : Signs) (a : ℤ)
    (n : ℕ) (i j : Fin f.dim) :
    ‖f.Tprod r (letters x a) n i j‖ ≤ ‖read f (r^2) x a n‖ := by
  induction n generalizing a i j with
  | zero => simp [Tprod, Matrix.one_apply]; split <;> simp
  | succ n ih =>
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; rw [Tprod_entry _ _ (sq_letters x a)]; exact le_rfl
      have hleft : ‖read f (r^2) x (a+1) n‖ ≤ 2*‖read f (r^2) x a (n+1)‖ := by
        rw [read_reverse f r x (a+1) n, read_reverse f r x a (n+1),
          show a+(↑(n+1) : ℤ)+1 = a+1+n+1 by omega]
        exact ratio_bound _ hr _ _ _
      rw [drop_first, Matrix.mul_apply]
      apply sum_bound f _ (norm_nonneg _)
      intro k
      rw [norm_mul]
      refine (mul_le_mul ((ih (a+1) 0 k).trans hleft) (f.T_off hr (norm_letters _ _ _) k j (.inr hj))
        (norm_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)
    · have he : f.Tprod r (letters x a) (n+1) = f.T r (letters x a (n+1)) * f.Tprod r (letters x a) n := by
        simp [Tprod, List.range_succ]
      rw [he, Matrix.mul_apply]
      apply sum_bound f _ (norm_nonneg _)
      intro k
      rw [norm_mul]
      refine (mul_le_mul (f.T_off hr (norm_letters _ _ _) i k (.inl hi))
        ((ih a k j).trans (ratio_bound _ hr _ _ _)) (norm_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)

end StrictStability.Fold.Form