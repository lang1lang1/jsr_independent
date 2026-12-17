module

public import StrictStability.Signed

@[expose] public section

open Matrix Polynomial
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Denom

/-- Coordinates in the quadratic order with basis `1,z`. -/
def order (z : ℂ) (m : ℤ) (hz : z^2+z+m=0) : Subring ℂ where
  carrier := {x | ∃ a b : ℤ, x = a + b*z}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast;ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast;ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-m*b*d,a*d+b*c-b*d,?_⟩
    push_cast
    linear_combination b*d*hz

abbrev pos := order Herm.alpha 3 (by push_cast; exact Herm.alpha_root)
abbrev neg := order Signed.ω 1 (by push_cast; exact Signed.root)

theorem alpha : Herm.alpha ∈ pos := ⟨0,1,by simp⟩
theorem omega_mem : Signed.ω ∈ neg := ⟨0,1,by simp⟩

variable {R : Subring ℂ} {d r : ℂ} {a : ℕ}

theorem coeff {p : Polynomial ℂ} (q : Polynomial R) (h : q.map R.subtype = p) (i : ℕ) :
    p.coeff i ∈ R := by
  rw [← h, Polynomial.coeff_map]; exact (q.coeff i).2

theorem scaled_A (hr : d*r = 1) :
    C d^4 * A (C (r^2)^2 * X^2) = C d^4 + X^2 := by
  have he : (C d : Polynomial ℂ)^4 * C (r^2)^2 = 1 := by
    rw [← map_pow,← map_pow,← map_mul,← pow_mul,show 2*2=4 by decide,← mul_pow,hr,one_pow,map_one]
  rw [A,mul_add,mul_one,← mul_assoc,he,one_mul]

theorem scaled_W (hr : d*r = 1) (w : ℂ) :
    C d^4 * W (C w) (C (r^2)^2 * X^2) = C d^4 + C w * X^2 := by
  have he := scaled_A hr
  unfold A at he
  rw [mul_add,mul_one] at he
  rw [W,mul_add,mul_one,mul_left_comm (C d^4) (C w),add_left_cancel he]

theorem pos_a (hd : d ∈ pos) (hr : d*r = 1) (i : Fin Herm.plus.dim) :
    d^20 * Herm.plus.a (r^2) i ∈ pos := by
  rw [Form.a,← coeff_C_mul]
  refine coeff ((1-X^2+(X^2)^2) * (C (⟨d,hd⟩ : pos)^4 + X^2)^5) ?_ _
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_one,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Subring.coe_subtype,Form.P,positiveNum]
  rw [← scaled_A hr,map_pow C d 20]; ring

theorem neg_a (hd : d ∈ neg) (hr : d*r = 1) (i : Fin Signed.minus.dim) :
    d^32 * Signed.minus.a (r^2) i ∈ neg := by
  rw [Form.a,← coeff_C_mul]
  let w : neg := ⟨Signed.ω,omega_mem⟩
  let t : neg := ⟨d,hd⟩
  refine coeff (W (C w) (X^2)^2 * (C t^4+X^2)^7 * (C t^4+C w*X^2)) ?_ _
  simp [W,w,t,Form.P,signedNum,-map_pow]
  rw [← scaled_A hr,← scaled_W hr,map_pow C d 32]
  unfold W; ring

theorem pos_b (i : Fin Herm.plus.dim) : Herm.plus.b i ∈ pos := by
  refine coeff (H11 (C (⟨Herm.alpha,alpha⟩ : pos)) (X^2)) ?_ _
  simp [Form.Q,H11]

theorem neg_b (i : Fin Signed.minus.dim) : Signed.minus.b i ∈ neg := by
  refine coeff (signedDen (C (⟨Signed.ω,omega_mem⟩ : neg)) (X^2)) ?_ _
  simp [Form.Q,signedDen,W,A]

end StrictStability.Fold.Denom

