module

public import StrictStability.DenomSym

@[expose] public section

open Matrix
noncomputable section
namespace StrictStability.Fold.Signed

theorem pair_denominator (d : ℤ) (hd : d ≠ 0) (x : Bool) (i j : Double) :
    ∃ z : ℤ, (d:ℚ)^35 * pair (1/d) x i j = z := by
  let r : ℚ := 1/d
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have hr : (d:ℂ)*r = 1 := by simp [r,hd']
  have he (i j : Space) : ∃ a b : ℤ, (d:ℂ)^35 * raw r x i j = a+b*ω := Denom.neg_raw hr x i j
  choose a b hab using he
  let A : Matrix Space Space ℚ := Matrix.of fun i j => (a i j : ℚ)/d^35
  let B : Matrix Space Space ℚ := Matrix.of fun i j => (b i j : ℚ)/d^35
  have ht : transform * (Rat.castHom ℂ).mapMatrix (expand A B) = splitRep (raw r x) * transform := by
    apply intertwine
    intro i j
    simp only [A,B,of_apply,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow]
    field_simp
    linear_combination hab i j
  have hp : pair r x = expand A B := by
    have hu : IsUnit (transform (ι := Space)).det := isUnit_iff_ne_zero.mpr det_transform
    have hh := (pair_spec r x).trans ht.symm
    apply_fun (transform⁻¹ * ·) at hh
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu,Matrix.nonsing_inv_mul_cancel_left _ _ hu] at hh
    ext u v
    exact Rat.cast_injective (α := ℂ) (congrArg (fun M => M u v) hh)
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  change ∃ z : ℤ, (d:ℚ)^35 * pair r x i j = z
  rw [hp]
  rcases i with i|i <;> rcases j with j|j
  · exact ⟨a i j,by simp [expand,A]; field_simp⟩
  · exact ⟨-b i j,by simp [expand,B]; field_simp⟩
  · exact ⟨b i j,by simp [expand,B]; field_simp⟩
  · exact ⟨a i j-b i j,by simp [expand,A,B,mul_sub]; field_simp⟩

theorem denominator (k : ℕ) (x : Bool) (i j : Fin 126) :
    ∃ z : ℤ, (2:ℚ)^(35*k) * rational (1/2^k) x i j = z := by
  simpa [rational,← pow_mul,mul_comm k 35] using
    pair_denominator (2^k) (by positivity) x (index.symm i) (index.symm j)

end StrictStability.Fold.Signed


