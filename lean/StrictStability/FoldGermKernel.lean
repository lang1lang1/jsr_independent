module

public import StrictStability.FoldGerm

@[expose] public section

/-! The four surviving coefficients of the scaled rational kernels. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ
open PowerSeries

def g (f : Form ℂ) (i : ℕ) : B := ⟨fun s => coeff i (f.kernel s.val), 1, by
  intro s
  have hs : ‖(s.val : ℂ)‖ ≤ 1/256 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos s.property.1]; linarith [s.property.2]
  exact (f.coeff_kernel hs i).trans (pow_le_one₀ (by positivity) (by linarith))⟩

theorem g_large (f : Form ℂ) {i : ℕ} (hi : 5 ≤ i) : cls (g f i) = 0 := by
  apply zero_of_bound hi (16^i)
  intro s
  have hs : ‖(s.val : ℂ)‖ ≤ 1/256 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos s.property.1]; linarith [s.property.2]
  have h := f.coeff_kernel hs i
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos s.property.1, mul_pow] at h
  exact h

def numerator {S : Type} [CommRing S] (φ : ℂ →+* S) (s : S) (f : Form ℂ) (y : PowerSeries S) :=
  match f with
  | .basic => A y
  | .signed w _ => signedNum (C (φ w)) (C s) y
  | .positive _ _ => positiveNum (C s) y

def denominator {S : Type} [CommRing S] (φ : ℂ →+* S) (f : Form ℂ) (y : PowerSeries S) :=
  match f with
  | .basic => 1
  | .signed w _ => signedDen (C (φ w)) y
  | .positive a _ => H11 (C (φ a)) y

private theorem map_K {S : Type} [CommRing S] (φ : ℂ →+* B) (p : B) (f : Form ℂ) (ψ : B →+* S) :
    PowerSeries.map ψ (denominator φ f (C p * X)) = denominator (ψ.comp φ) f (C (ψ p) * X) ∧
    PowerSeries.map ψ (numerator φ p f (C p * X)) = numerator (ψ.comp φ) (ψ p) f (C (ψ p) * X) := by
  cases f <;> simp [numerator, denominator, H11, A, Fold.W, map_ofNat, signedNum, signedDen, positiveNum]

theorem kernel_eq (f : Form ℂ) :
    denominator cplx f (C z * X) * PowerSeries.map cls (mk (g f)) = numerator cplx z f (C z * X) := by
  have he : denominator const f (C param * X) * mk (g f) = numerator const param f (C param * X) := by
    apply PowerSeries.ext
    intro i
    apply Germ.ext
    intro s
    have hh : PowerSeries.map (eval s) (mk (g f)) = f.kernel s.val := by
      ext j; rw [coeff_map, coeff_mk]; rfl
    rw [← coeff_map, ← coeff_map, map_mul, hh, (map_K const param f (eval s)).1,
      (map_K const param f (eval s)).2]
    have h := f.kernel_mul (s.val : ℂ)
    cases f <;> exact congrArg (coeff i) h
  have h := congrArg (PowerSeries.map cls) he
  rw [map_mul, (map_K const param f cls).1, (map_K const param f cls).2] at h
  exact h

section
variable {S : Type} [CommRing S]

theorem pow_gone {x : S} (h : x^5 = 0) (n : ℕ) (hn : 5 ≤ n) : x^n = 0 := pow_eq_zero_of_le hn h

set_option maxHeartbeats 2000000 in
theorem positive_static {a y : S} (ha : a^2+a+3 = 0) (hy : y^5 = 0) :
    H11 a y * (1 + (-1+a)*y + (-a)*y^2 + (2+a)*y^4) = 1-y+y^2 := by
  unfold H11
  have h := pow_gone hy
  simp only [hy,h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)]
  ring_nf
  simp only [hy,h 6 (by decide),h 7 (by decide),h 8 (by decide),zero_mul,mul_zero,add_zero,sub_zero]
  linear_combination (-y^2 + 2*y^4) * ha

set_option maxHeartbeats 2000000 in
theorem signed_static {w y : S} (hw : w^2+w+1 = 0) (hy : y^5 = 0) :
    signedDen w y * (1 + (-1+2*w)*y + (-3*w)*y^2 + (6+6*w)*y^4) = Fold.W w y ^ 2 := by
  unfold signedDen Fold.W A
  have h := pow_gone hy
  ring_nf
  simp only [hy,h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),
    h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide),zero_mul,add_zero,sub_zero]
  linear_combination (-y^2 + 6*y^4) * hw


private theorem moving {b : S} (hb : b^2 = 0) (n : ℕ) : A b ^ n = 1 + n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, A, Nat.cast_succ]
    linear_combination (n:S)*hb

end

structure Data where
  a : ℂ
  b : ℂ
  d : ℂ
  e : ℂ

def data : Form ℂ → Data
  | .basic => ⟨1,0,0,0⟩
  | .positive a _ => ⟨-1+a,-a,2+a,5⟩
  | .signed w _ => ⟨-1+2*w,-3*w,6+6*w,7+w⟩

abbrev φ := (C : R →+* PowerSeries R).comp cplx

def poly (u : Data) (y m : PowerSeries R) :=
  (1 + φ u.a*y + φ u.b*y^2 + φ u.d*y^4) * (1 + φ u.e*m)

private theorem formula (f : Form ℂ) (y m : PowerSeries R) (hy : y^5 = 0) (hm : m^2 = 0)
    (he : m = (C z)^2 * y) :
    denominator cplx f y * poly (data f) y m = numerator cplx z f y := by
  cases f with
  | basic => simp [data, poly, denominator, numerator, A]
  | positive a ha =>
    have h : (φ a)^2+φ a+3 = 0 := by simpa [map_ofNat] using congrArg φ ha
    simp only [data, poly, denominator, numerator, positiveNum, ← he, ← mul_assoc, map_add,
      map_neg, map_one, map_ofNat]
    rw [show C (cplx a) = φ a from rfl, positive_static h hy, moving hm]
    norm_num
  | signed w hw =>
    have h : (φ w)^2+φ w+1 = 0 := by simpa using congrArg φ hw
    simp only [data, poly, denominator, numerator, signedNum, ← he, map_add, map_mul, map_neg,
      map_one, map_ofNat]
    rw [← mul_assoc, show C (cplx w) = φ w from rfl, signed_static h hy, moving hm, show Fold.W (φ w) m = 1 + φ w*m from rfl]
    norm_num
    linear_combination -(7:PowerSeries R) * Fold.W (φ w) y ^ 2 * φ w * hm

theorem g_poly (f : Form ℂ) : PowerSeries.map cls (mk (g f)) =
    poly (data f) (C z * X) ((C z)^2 * (C z * X)) := by
  have hu : IsUnit (denominator cplx f (C z * X)) := by
    rw [isUnit_iff_constantCoeff]
    cases f <;> simp [denominator, H11, signedDen, A, Fold.W]
  apply hu.mul_left_cancel
  rw [kernel_eq, formula _ _ _ _ _ rfl]
  · rw [mul_pow, ← map_pow, fifth, map_zero, zero_mul]
  · rw [← mul_assoc, ← pow_succ, mul_pow, ← pow_mul, ← map_pow, pow_gone fifth 6 (by decide), map_zero, zero_mul]


theorem coeffs (f : Form ℂ) :
    cls (g f 1) = cplx (data f).a * z + cplx (data f).e * z^3 ∧
    cls (g f 2) = cplx (data f).b * z^2 + cplx (data f).a * cplx (data f).e * z^4 ∧
    cls (g f 3) = 0 ∧ cls (g f 4) = cplx (data f).d * z^4 := by
  have h (i : ℕ) := congrArg (coeff i) (g_poly f)
  have h' (i : ℕ) : cls (g f i) = coeff i (poly (data f) (C z * X) ((C z)^2 * (C z * X))) := by
    simpa only [coeff_map, coeff_mk] using h i
  rw [h' 1,h' 2,h' 3,h' 4]
  let u := data f
  have hp : poly u (C z * X) ((C z)^2 * (C z * X)) =
      1 + C (cplx u.a*z + cplx u.e*z^3)*X + C (cplx u.b*z^2+cplx u.a*cplx u.e*z^4)*X^2 +
      C (cplx u.d*z^4)*X^4 + C (cplx u.b*cplx u.e*z^5)*X^3 + C (cplx u.d*cplx u.e*z^7)*X^5 := by
    simp only [poly, φ, RingHom.comp_apply, map_add, map_mul, map_pow]; ring
  rw [hp, fifth, pow_gone fifth 7 (by decide)]
  simp only [map_add (coeff _), coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num [u]

end StrictStability.Fold.Loss.Germ
