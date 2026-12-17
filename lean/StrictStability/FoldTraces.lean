module

public import StrictStability.FoldPeriod

@[expose] public section

/-! Low-order log-ratio coefficients in the adjacent sign products. -/

namespace StrictStability.Fold.Loss

def pm (a : Bool) : ℤ := if a then 1 else -1

def adjacent (x : Word) (i : ℕ) : Bool := x i == x (i+1)

theorem adjacent_eq (x : Word) (i : ℕ) :
    (adjacent x i == adjacent x (i+1)) = d x i := by
  have he : ∀ a b c : Bool, ((a == b) == (b == c)) = (a == c) := by decide
  exact he _ _ _

/-- Traces after adding the basic kernel. The arguments are successive pair
products, starting at the right-hand end of the window. -/
def linear2 (pos : Bool) (x y z : ℤ) : ℤ :=
  c pos * (x*y) + (if pos then 1 else 3) * (1+x*z)

def linear3 (pos : Bool) (x y z u : ℤ) : ℤ :=
  let E := x*(y*z+1)
  let F := x*y*u+x*z*(y+z+u)
  (if pos then 21 else 24)*(E+x*(x*y)) + (if pos then 4 else 3)*(F+x*(x*z)) +
    (if pos then 17 else 21)*x

def linear4 (pos : Bool) (x y z u v w t : ℤ) : ℤ :=
  let B := x*y
  let C := x*z
  let E := x*(y*z+1)
  let F := x*y*u+C*(y+z+u)
  let X := x*(y*(z*u+1)+2*z+y)+x*E+B
  let Y := x*(y*z*v+y*u*(z+u+v)+2*u)+C*(y*z+z*u+u*v+3+y*z+y*u+z*u)+x*F+B*C+C
  let Z := C*(y*u+z*v+u*w)
  let K := 2*B+C+1
  let Q := x*z*v*t
  if pos then -46*X-17*Y-5*Z-15*K+3*Q-37 else -90*X-33*Y-9*Z-29*K+6*Q-72

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem traces : ∀ pos x y z u v w t : Bool,
    let a := t == w
    let b := w == v
    let c' := v == u
    let d' := u == z
    let e := z == y
    let f := y == x
    let l₃ := linear3 pos (pm x) (pm y) (pm z) (pm u)
    let l₄ := linear4 pos (pm x) (pm y) (pm z) (pm u) (pm v) (pm w) (pm t)
    linear2 pos (pm x) (pm y) (pm z) = c pos * (2 * (bit e * bit f) + (bit f-bit e)) ∧
    (pairCount a b c' d' e f = 0 → l₃ = (if pos then 34 else 42) * pm x * (bit e + bit f) ∧
      l₄ = fourth pos a b c' d' e f) ∧ -(2*256^3) ≤ l₃ ∧ -(2*256^4) ≤ l₄ := by
  decide +kernel

def coeff3 (pos : Bool) (x : Word) (i : ℕ) :=
  linear3 pos (pm (adjacent x (i+6))) (pm (adjacent x (i+5))) (pm (adjacent x (i+4)))
    (pm (adjacent x (i+3)))

def coeff4 (pos : Bool) (x : Word) (i : ℕ) :=
  linear4 pos (pm (adjacent x (i+6))) (pm (adjacent x (i+5))) (pm (adjacent x (i+4)))
    (pm (adjacent x (i+3))) (pm (adjacent x (i+2))) (pm (adjacent x (i+1))) (pm (adjacent x i))

theorem expansion (pos : Bool) (x : Word) :
    (∀ i, linear2 pos (pm (adjacent x (i+6))) (pm (adjacent x (i+5)))
      (pm (adjacent x (i+4))) = second pos x i) ∧
    Coefficients pos x (coeff3 pos x) (coeff4 pos x) := by
  have h (i : ℕ) := traces pos (adjacent x (i+6)) (adjacent x (i+5)) (adjacent x (i+4))
    (adjacent x (i+3)) (adjacent x (i+2)) (adjacent x (i+1)) (adjacent x i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> have hh := h i <;>
    rw [adjacent_eq x i, adjacent_eq x (i+1), adjacent_eq x (i+2), adjacent_eq x (i+3),
      adjacent_eq x (i+4), adjacent_eq x (i+5)] at hh
  · exact hh.1
  · exact fun hi => (hh.2.1 hi).1
  · exact fun hi => (hh.2.1 hi).2
  · exact hh.2.2.1
  · exact hh.2.2.2
theorem quartic_period {x : Word} {p : ℕ} (hx : ∀ i, x (p+i) = x i) (pos : Bool)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2^200) :
    2 * s^4 * (∑ i ∈ Finset.range p, defect x i : ℤ) ≤
      ∑ i ∈ Finset.range p, polynomial pos x (coeff3 pos x) (coeff4 pos x) s i :=
  period_polynomial hx (expansion pos x).2 hs hs'

end StrictStability.Fold.Loss
