module

public import StrictStability.DenomMatrix

@[expose] public section

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Denom

variable {K : Type} [NormedField K]

def linear (d : ℤ) (x : Bool) : Square 2 ℤ := !![d,if x then 1 else -1; -(if x then 1 else -1),0]

theorem linear_eq {d : ℤ} {r : K} (hr : (d:K)*r = 1) (x : Bool) (i j : Fin 2) :
    (linear d x i j : K) = (d:K)*(Form.basic : Form K).T r (sign x) i j := by
  rw [Positive.basic_T]
  fin_cases i <;> fin_cases j <;> cases x <;> simp [linear,sign,hr]

theorem square {d : ℤ} {r : K} (hr : (d:K)*r = 1) (x : Bool) (i j : Fin 3) :
    ((Sym.square (linear d x) i j : ℤ) : K) = (d:K)^2*Sym.square ((Form.basic : Form K).T r (sign x)) i j := by
  fin_cases i <;> fin_cases j <;> simp [Sym.square,linear_eq hr] <;> ring

set_option maxHeartbeats 600000 in
theorem cube {d : ℤ} {r : K} (hr : (d:K)*r = 1) (x : Bool) (i j : Fin 4) :
    ((Sym.cube (linear d x) i j : ℤ) : K) = (d:K)^3*Sym.cube ((Form.basic : Form K).T r (sign x)) i j := by
  fin_cases i <;> fin_cases j <;> simp [Sym.cube,linear_eq hr] <;> ring

theorem neg_raw {d : ℤ} {r : ℂ} (hr : (d:ℂ)*r = 1) (x : Bool) (i j : Signed.Space) :
    (d:ℂ)^35*Signed.raw r x i j ∈ neg := by
  rw [Signed.raw,kroneckerMap_apply,show (35:ℕ)=2+33 by decide,pow_add,mul_mul_mul_comm,← square hr]
  have hi (z : ℤ) : (z:ℂ) ∈ neg := ⟨z,0,by simp⟩
  exact neg.mul_mem (hi _) (neg_T (hi _) hr _ _ _)

end StrictStability.Fold.Denom


