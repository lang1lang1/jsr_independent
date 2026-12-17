module

public import StrictStability.FoldGermRec

@[expose] public section

/-! Local fourth-order formula for the normalized last-letter recurrence. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ

def Kind (pos : Bool) (f : Form ℂ) (p : ℕ) : Prop := match f with
  | .basic => False
  | .signed .. => pos = false ∧ p = 4
  | .positive .. => pos = true ∧ p = 3

theorem Kind.bar {pos : Bool} {f : Form ℂ} {p : ℕ} (h : Kind pos f p) : Kind pos f.bar p := by
  cases f <;> exact h

def d1 (u : Data) (x : ℂ) := u.a*x
def d2 (u : Data) (x y r : ℂ) := u.a^2*x*y + u.b*x*r
def d3 (u : Data) (x y r s : ℂ) :=
  u.a^3*x*(y*r+1) + u.a*u.b*(x*y*s+x*r*(y+r+s)) + u.e*x
private def h2 (u : Data) (x y r : ℂ) := d2 u x y r + u.a^2
private def h3 (u : Data) (x y r s : ℂ) := d3 u x y r s + 2*u.a*(u.a^2*y+u.b*r) + u.a^3*x

/-- Seven adjacent products indexed from the right, newest first. -/
def localFour (u : Data) (x y r s t w q : ℂ) : Four :=
  ⟨d1 u x, d2 u x y r, d3 u x y r s,
    u.a^4*x*(y*(r*s+1)+2*r+y) +
    u.a^2*u.b*(x*(y*r*t+y*s*(r+s+t)+2*s)+x*r*(y*r+r*s+s*t+3+y*r+y*s+r*s)) +
    u.b^2*x*r*(y*s+r*t+s*w)+u.a*u.e*(2*x*y+x*r)+u.d*x*r*t*q⟩

namespace Law
variable {u : Data} {p : ℕ → ℂ} {D H : ℕ → R} (h : Law u p D H)
include h

private theorem sign (n : ℕ) : cplx (p n)^2 = 1 := by rw [← map_pow,h.signs,map_one]

private theorem inv4 (n : ℕ) : z^4*H n = z^4 := by
  linear_combination z^4*h.unit n + H n*h.small n

private theorem inv3 (n : ℕ) : z^3*H (n+2) = z^3 + z^4*cplx (d1 u (p n)) := by
  have hd := h.first n
  rw [show z^4*cplx u.a*cplx (p n)*H (n+1) = z^4*H (n+1)*cplx u.a*cplx (p n) by ring, h.inv4] at hd
  simp only [d1,map_mul]
  linear_combination z^3*h.unit (n+2) + H (n+2)*hd + cplx u.a*cplx (p n)*h.inv4 (n+2)

private theorem inv2 (n : ℕ) : z^2*H (n+4) = z^2 + z^3*cplx (d1 u (p (n+2))) +
    z^4*cplx (h2 u (p (n+2)) (p (n+1)) (p n)) := by
  have hd : z^2*D (n+4) = z^3*cplx (d1 u (p (n+2))) + z^4*cplx (d2 u (p (n+2)) (p (n+1)) (p n)) := by
    have hi := h.inv3 (n+1)
    simp only [d1,d2,map_mul,map_add,map_pow] at hi ⊢
    linear_combination h.second n + cplx u.a*cplx (p (n+2))*hi +
      cplx u.b*cplx (p (n+2))*cplx (p n)*(H (n+2)*H (n+1)*h.inv4 (n+3) + H (n+1)*h.inv4 (n+2) + h.inv4 (n+1))
  have hi := h.inv3 (n+2)
  simp only [h2,d1,map_mul,map_add,map_pow] at hd hi ⊢
  linear_combination z^2*h.unit (n+4) + H (n+4)*hd + cplx u.a*cplx (p (n+2))*hi +
    cplx (d2 u (p (n+2)) (p (n+1)) (p n))*h.inv4 (n+4) + z^4*cplx u.a^2*h.sign (n+2)

private theorem triple3 (n : ℕ) : z^3*H (n+4)*H (n+3)*H (n+2) =
    z^3+z^4*cplx (u.a*(p (n+2)+p (n+1)+p n)) := by
  have i := h.inv3 (n+2)
  have j := h.inv3 (n+1)
  have k := h.inv3 n
  simp only [d1,map_mul,map_add] at i j k ⊢
  linear_combination H (n+3)*H (n+2)*i + H (n+2)*j + k +
    cplx u.a*cplx (p (n+2))*H (n+2)*h.inv4 (n+3) +
    cplx u.a*(cplx (p (n+2))+cplx (p (n+1)))*h.inv4 (n+2)

private theorem delta1 (n : ℕ) : z*D (n+6) = z^2*cplx (d1 u (p (n+4))) +
    z^3*cplx (d2 u (p (n+4)) (p (n+3)) (p (n+2))) +
    z^4*cplx (d3 u (p (n+4)) (p (n+3)) (p (n+2)) (p (n+1))) := by
  have i := h.inv2 (n+1)
  have j := h.triple3 (n+1)
  simp only [d1,h2,d2,d3,map_mul,map_add,map_pow,map_one] at i j ⊢
  linear_combination h.third n + cplx u.a*cplx (p (n+4))*i + cplx u.e*cplx (p (n+4))*h.inv4 (n+5) +
    cplx u.b*cplx (p (n+4))*cplx (p (n+2))*j

set_option maxHeartbeats 800000 in
private theorem inv1 (n : ℕ) : z*H (n+6) = z + z^2*cplx (d1 u (p (n+4))) +
    z^3*cplx (h2 u (p (n+4)) (p (n+3)) (p (n+2))) +
    z^4*cplx (h3 u (p (n+4)) (p (n+3)) (p (n+2)) (p (n+1))) := by
  have i := h.inv2 (n+2)
  have j := h.inv3 (n+4)
  have hd := h.delta1 n
  simp only [d1,h2,h3,d2,map_mul,map_add,map_pow,map_ofNat] at i j hd ⊢
  linear_combination z*h.unit (n+6) + H (n+6)*hd + cplx u.a*cplx (p (n+4))*i +
    (cplx u.a^2*cplx (p (n+4))*cplx (p (n+3))+cplx u.b*cplx (p (n+4))*cplx (p (n+2)))*j +
    cplx (d3 u (p (n+4)) (p (n+3)) (p (n+2)) (p (n+1)))*h.inv4 (n+6) +
    (z^3*cplx u.a^2+2*z^4*cplx u.a*(cplx u.a^2*cplx (p (n+3))+cplx u.b*cplx (p (n+2))))*h.sign (n+4)

private theorem triple4 (n : ℕ) : z^4*H (n+3)*H (n+2)*H (n+1) = z^4 := by
  rw [h.inv4,h.inv4,h.inv4]

private theorem seven4 (n : ℕ) : z^4*H (n+7)*H (n+6)*H (n+5)*H (n+4)*H (n+3)*H (n+2)*H (n+1) = z^4 := by
  rw [h.inv4,h.inv4,h.inv4,h.inv4,h.inv4,h.inv4,h.inv4]

private def tripleCoeff (u : Data) (y r s t w : ℂ) :=
  u.a^2*(y*r+r*s+s*t+3+y*r+y*s+r*s)+u.b*(y*s+r*t+s*w)

set_option maxHeartbeats 1200000 in
private theorem triple2 (n : ℕ) : z^2*H (n+6)*H (n+5)*H (n+4) = z^2 +
    z^3*cplx (u.a*(p (n+4)+p (n+3)+p (n+2))) +
    z^4*cplx (tripleCoeff u (p (n+4)) (p (n+3)) (p (n+2)) (p (n+1)) (p n)) := by
  have i := h.inv2 (n+2)
  have j := h.inv2 (n+1)
  have k := h.inv2 n
  have l := h.inv3 (n+3)
  have m := h.inv3 (n+2)
  simp only [d1,h2,d2,tripleCoeff,map_mul,map_add,map_pow,map_ofNat] at i j k l m ⊢
  linear_combination H (n+5)*H (n+4)*i + H (n+4)*j + k +
    cplx u.a*cplx (p (n+4))*H (n+4)*l + cplx u.a*(cplx (p (n+4))+cplx (p (n+3)))*m +
    (cplx u.a^2*cplx (p (n+4))*cplx (p (n+3))+cplx u.b*cplx (p (n+4))*cplx (p (n+2))+cplx u.a^2)*
      H (n+4)*h.inv4 (n+5) +
    (cplx u.a^2*(2*cplx (p (n+4))*cplx (p (n+3))+cplx (p (n+3))*cplx (p (n+2))+2) +
      cplx u.b*(cplx (p (n+4))*cplx (p (n+2))+cplx (p (n+3))*cplx (p (n+1))))*h.inv4 (n+4)

set_option maxHeartbeats 2000000 in
theorem expand (n : ℕ) : D (n+8) = (localFour u (p (n+6)) (p (n+5)) (p (n+4))
    (p (n+3)) (p (n+2)) (p (n+1)) (p n)).value := by
  have i := h.inv1 (n+1)
  have j := h.inv3 (n+5)
  have k := h.triple2 (n+1)
  simp only [Four.value,localFour,d1,h2,h3,d2,d3,tripleCoeff,map_mul,map_add,map_pow,map_one,map_ofNat] at i j k ⊢
  linear_combination h.fourth n + cplx u.a*cplx (p (n+6))*i + cplx u.e*cplx (p (n+6))*j +
    cplx u.b*cplx (p (n+6))*cplx (p (n+4))*k +
    cplx u.a*cplx u.e*cplx (p (n+6))*cplx (p (n+4))*h.triple4 (n+4) +
    cplx u.d*cplx (p (n+6))*cplx (p (n+4))*cplx (p (n+2))*cplx (p n)*h.seven4 n

end Law
end StrictStability.Fold.Loss.Germ
