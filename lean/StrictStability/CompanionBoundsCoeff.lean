module

public import StrictStability.FoldBounds

@[expose] public section

/-! Coefficient bounds for the finite companion columns. -/

noncomputable section
namespace StrictStability.Fold.Form
open Polynomial
variable {K : Type*} [NormedField K]

private theorem mul_factor (p : K[X]) {M : ℝ} (hm : 0 ≤ M) (hp : ∀ n, ‖p.coeff n‖ ≤ M)
    (u : K) (j n : ℕ) : ‖(p * (1 + C u * X ^ j)).coeff n‖ ≤ M * (1 + ‖u‖) := by
  rw [mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_pow', mul_add, mul_one]
  apply (norm_add_le ..).trans
  refine add_le_add (hp n) ?_
  split
  · rw [coeff_mul_C, norm_mul]; exact mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _)
  · rw [norm_zero]; positivity

private theorem mul_power (p : K[X]) {M : ℝ} (hm : 0 ≤ M) (hp : ∀ n, ‖p.coeff n‖ ≤ M)
    (u : K) (j k n : ℕ) : ‖(p * (1 + C u * X ^ j)^k).coeff n‖ ≤ M * (1 + ‖u‖)^k := by
  induction k generalizing n with
  | zero => simpa using hp n
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact mul_factor _ (by positivity) ih u j n

private theorem root_unit {w : K} (hw : w^2+w+1 = 0) : ‖w‖ = 1 := by
  have he : w^3 = 1 := by linear_combination (w - 1) * hw
  have hc := congrArg (fun z : K => ‖z‖) he
  simp only [norm_pow, norm_one] at hc
  exact (pow_left_strictMonoOn₀ (by decide : 3 ≠ 0)).injOn (norm_nonneg _) zero_le_one (by simpa using hc)

private theorem one_coeff (n : ℕ) : ‖(1 : K[X]).coeff n‖ ≤ 1 := by
  rw [coeff_one]; split <;> simp

private theorem base_coeff (n : ℕ) : ‖(1 + X^2 : K[X]).coeff n‖ ≤ 2 := by
  simpa using mul_factor 1 zero_le_one (one_coeff (K := K)) 1 2 n |>.trans (show (1:ℝ) * (1+‖(1:K)‖) ≤ 2 by norm_num)

private theorem plus_coeff (n : ℕ) : ‖(1-X^2+(X^2)^2 : K[X]).coeff n‖ ≤ 3 := by
  rw [coeff_add, coeff_sub, ← pow_mul, coeff_X_pow, coeff_X_pow]
  have h (i : ℕ) : ‖(if n = i then (1:K) else 0)‖ ≤ 1 := by split <;> simp
  exact (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add (one_coeff _) (h _))) (h _)).trans (by norm_num))

theorem companion_a (f : Form K) {s : K} (hs : ‖s‖ ≤ 1/256) (n : ℕ) : ‖(f.P s).coeff n‖ ≤ 5 := by
  have h2 : ‖s^2‖ ≤ (1/256:ℝ)^2 := by rw [norm_pow]; gcongr
  cases f with
  | basic => exact (base_coeff n).trans (by norm_num)
  | positive a ha =>
    have h := mul_power _ (by norm_num : (0:ℝ) ≤ 3) (plus_coeff (K := K)) (s^2) 2 5 n
    rw [map_pow] at h
    refine h.trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right h2 1) 5) (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)
  | signed w hw =>
    have hw' := root_unit hw
    have h (i : ℕ) : ‖((1+C w*X^2)^2).coeff i‖ ≤ 4 := by
      simpa [hw', show (1+1:ℝ)^2 = 4 by norm_num] using mul_power 1 zero_le_one one_coeff w 2 2 i
    have h' := mul_power _ (by norm_num : (0:ℝ) ≤ 4) h (s^2) 2 7
    have h'' := mul_factor _ (by positivity) h' (w*s^2) 2 n
    rw [map_mul, map_pow, mul_assoc (C w) (C s ^ 2), norm_mul, hw', one_mul] at h''
    refine h''.trans ?_
    calc
      _ ≤ 4 * (1 + (1/256:ℝ)^2)^7 * (1 + (1/256:ℝ)^2) := by gcongr
      _ ≤ _ := by norm_num

private theorem nat_bound (n : ℕ) : ‖(n : K)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le ..).trans (add_le_add ih (by simp))

private theorem H11_coeff {a : K} (ha : a^2+a+3 = 0) (n : ℕ) :
    ‖(H11 (C a) (X^2)).coeff n‖ ≤ 16 := by
  have h₂ : ‖(2:K)‖ ≤ 2 := by simpa using nat_bound (K := K) 2
  have h₃ : ‖(3:K)‖ ≤ 3 := by simpa using nat_bound (K := K) 3
  have h₄ : ‖(4:K)‖ ≤ 4 := by simpa using nat_bound (K := K) 4
  have h : ‖a‖ ≤ 3 := by
    have he : ‖a‖^2 ≤ ‖a‖ + 3 := by
      rw [← norm_pow, show a^2 = -(a+3) by linear_combination ha, norm_neg]
      exact (norm_add_le ..).trans (add_le_add le_rfl h₃)
    nlinarith [norm_nonneg a]
  have he : H11 (C a) (X^2) = (1 : K[X]) - C a*X^2 + C (-2-a)*X^4 + C (-2+a)*X^6 +
      C (2+2*a)*X^8 + C 4*X^10 - C (2*a)*X^12 + C (-3-a)*X^14 + C (-1+a)*X^16 +
      C (1+a)*X^18 + X^20 := by simp [H11, map_ofNat]; ring
  rw [he]
  simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_one, coeff_X_pow]

  have h₂a : ‖(2:K)*a‖ ≤ 6 := by
    rw [norm_mul]
    exact (mul_le_mul h₂ h (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hlist : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨
      n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ (n ≠ 0 ∧ n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8 ∧ n ≠ 10 ∧
      n ≠ 12 ∧ n ≠ 14 ∧ n ≠ 16 ∧ n ≠ 18 ∧ n ≠ 20) := by omega
  rcases hlist with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨h0,h2,h4,h6,h8,h10,h12,h14,h16,h18,h20⟩
  all_goals simp_all only [↓reduceIte, add_zero, sub_zero, norm_zero]
  all_goals norm_num
  all_goals linarith [norm_one (α := K), norm_mul (2:K) a, norm_sub_le (-2:K) a, norm_add_le (-2:K) a, norm_neg (2:K), norm_add_le (2:K) (2*a), norm_sub_le (-3:K) a, norm_neg (3:K), norm_add_le (-1:K) a, norm_neg (1:K), norm_add_le (1:K) a]

theorem companion_b (f : Form K) (n : ℕ) : ‖f.Q.coeff n‖ ≤ 16 := by
  cases f with
  | basic => exact (one_coeff n).trans (by norm_num)
  | positive a ha => exact H11_coeff ha n
  | signed w hw =>
    have h := mul_power _ (by norm_num : (0:ℝ) ≤ 2) (base_coeff (K := K)) w (2*3) 3 n
    rw [pow_mul, root_unit hw] at h
    exact h.trans (by norm_num)

@[simp] theorem companion_a_zero (f : Form K) (s : K) : f.a s 0 = 0 := by
  have h : (f.P s : PowerSeries K) = double (f.num (PowerSeries.C s) PowerSeries.X) := by
    let φ : PowerSeries K →+* PowerSeries K := (PowerSeries.expand 2 (by decide)).toRingHom
    have hφ : ∀ k : K, φ (PowerSeries.C k) = PowerSeries.C k := fun _ => PowerSeries.expand_C _ _ _
    have hX : φ PowerSeries.X = PowerSeries.X^2 := PowerSeries.expand_X _ _
    change _ = φ _
    rw [map_num _ _ hφ, hφ, hX, ← Polynomial.eval₂_C_X_eq_coe]
    cases f <;> simp [P, num, A, W, signedNum, positiveNum, Polynomial.eval₂_pow]
  change (f.P s).coeff 1 = 0
  rw [← Polynomial.coeff_coe, h, double, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by decide)]

theorem companion_b_one (f : Form K) : f.Q.coeff 1 = 0 := by
  have h : (f.Q : PowerSeries K) = double (f.den PowerSeries.X) := by
    let φ : PowerSeries K →+* PowerSeries K := (PowerSeries.expand 2 (by decide)).toRingHom
    have hφ : ∀ k : K, φ (PowerSeries.C k) = PowerSeries.C k := fun _ => PowerSeries.expand_C _ _ _
    have hX : φ PowerSeries.X = PowerSeries.X^2 := PowerSeries.expand_X _ _
    change _ = φ _
    rw [map_den _ _ hφ, hX, ← Polynomial.eval₂_C_X_eq_coe]
    cases f <;> simp [Q, den, A, W, signedDen, H11, Polynomial.eval₂_pow]
  rw [← Polynomial.coeff_coe, h, double, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by decide)]

end StrictStability.Fold.Form



