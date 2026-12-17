module

public import StrictStability.FoldGermD

@[expose] public section

/-! Traces of the four local logarithmic coefficients in the two quadratic fields. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ

private def collected (u : Data) (x y r s t w q : ℝ) : Four :=
  let B := x*y
  let C := x*r
  let E := x*(y*r+1)
  let F := x*y*s+C*(y+r+s)
  let X := x*(y*(r*s+1)+2*r+y)+x*E+B
  let Y := x*(y*r*t+y*s*(r+s+t)+2*s)+C*(y*r+r*s+s*t+3+y*r+y*s+r*s)+x*F+B*C+C
  let Z := C*(y*s+r*t+s*w)
  let K := 2*B+C+1
  let Q := x*r*t*q
  ⟨u.a * ↑x,
   u.a^2 * ↑(B+1/2) + u.b * ↑C,
   u.a^3 * ↑(E+x*B+x/3) + (u.a*u.b) * ↑(F+x*C) + u.e * ↑x,
   u.a^4 * ↑(X+3/4) + (u.a^2*u.b) * ↑Y + u.b^2 * ↑(Z+1/2) + (u.a*u.e) * ↑K + u.d * ↑Q⟩

private theorem pm_sq (x : Bool) : (pm x:ℂ)^2 = 1 := by cases x <;> norm_num [pm]

set_option maxHeartbeats 2000000 in
private theorem collect (u : Data) (x y r s t w q : Bool) :
    (localFour u (pm x) (pm y) (pm r) (pm s) (pm t) (pm w) (pm q)).logSeries =
    collected u (pm x) (pm y) (pm r) (pm s) (pm t) (pm w) (pm q) := by
  have hc : (pm x:ℂ)^3 = (pm x:ℂ) := by rw [pow_succ,pm_sq,one_mul]
  have hd : (pm x:ℂ)^4 = 1 := by rw [pow_succ,hc,← sq,pm_sq]
  simp only [localFour, Four.logSeries, d1, d2, d3, collected]
  push_cast
  congr 1 <;> ring_nf <;> simp only [hd,hc,pm_sq] <;> ring

private theorem root_parts {a : ℂ} {m : ℝ} (hm : 1 ≤ m) (ha : a^2+a+m = 0) :
    a.re = -1/2 ∧ a.im^2 = m-1/4 := by
  have h₁ := congrArg Complex.re ha
  have h₂ := congrArg Complex.im ha
  simp [pow_two] at h₁ h₂
  have hi : a.im ≠ 0 := by
    intro h
    rw [h] at h₁
    nlinarith [sq_nonneg (a.re+1/2)]
  have hx := (mul_eq_zero.mp (show (2*a.re+1)*a.im = 0 by linarith)).resolve_right hi
  exact ⟨by linarith,by nlinarith⟩

private theorem mul_real (a : ℂ) (x : ℝ) : (a*(x:ℂ)).re = a.re*x := by simp

private def summary (pos : Bool) (p : ℕ) (u : Data) :=
  (p:ℝ) + 2*u.a.re = 0 ∧ (p:ℝ)+2*(u.a^2).re = (c pos:ℝ) ∧
  2*u.b.re = (if pos then 1 else 3) ∧
  (p:ℝ)+2*(u.a^3).re = (if pos then 21 else 24) ∧
  2*(u.a*u.b).re = (if pos then 4 else 3) ∧
  2*u.e.re = (if pos then 10 else 13) ∧
  (p:ℝ)+2*(u.a^4).re = (if pos then -46 else -90) ∧
  2*(u.a^2*u.b).re = (if pos then -17 else -33) ∧
  2*(u.b^2).re = (if pos then -5 else -9) ∧
  2*(u.a*u.e).re = (if pos then -15 else -29) ∧
  2*u.d.re = (if pos then 3 else 6)

set_option maxHeartbeats 1600000 in
private theorem traces_of_kind {pos : Bool} {f : Form ℂ} {p : ℕ} (h : Kind pos f p) :
    summary pos p (data f) := by
  cases f with
  | basic => exact False.elim h
  | signed a ha =>
    obtain ⟨rfl,rfl⟩ := (show pos = false ∧ p = 4 from h)
    obtain ⟨hr,hi⟩ := root_parts (a := a) (m := 1) le_rfl (by simpa using ha)
    have hi' : a.im^4 = (1-1/4)^2 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,hi]
    norm_num [summary,data,c,pow_succ,Complex.mul_re,Complex.mul_im,hr]
    all_goals ring_nf
    all_goals norm_num [hi',hi]
  | positive a ha =>
    obtain ⟨rfl,rfl⟩ := (show pos = true ∧ p = 3 from h)
    obtain ⟨hr,hi⟩ := root_parts (a := a) (m := 3) (by norm_num) (by norm_num; exact ha)
    have hi' : a.im^4 = (3-1/4)^2 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,hi]
    norm_num [summary,data,c,pow_succ,Complex.mul_re,Complex.mul_im,hr]
    all_goals ring_nf
    all_goals norm_num [hi',hi]

set_option maxHeartbeats 2000000 in
theorem Kind.combine {pos : Bool} {f : Form ℂ} {p : ℕ} (hk : Kind pos f p) (x y r s t w q : Bool) :
    let A := (localFour (data .basic) (pm x) (pm y) (pm r) (pm s) (pm t) (pm w) (pm q)).logSeries
    let B := (localFour (data f) (pm x) (pm y) (pm r) (pm s) (pm t) (pm w) (pm q)).logSeries
    (p:ℝ)*A.a.re+2*B.a.re = 0 ∧
    (p:ℝ)*A.b.re+2*B.b.re = (linear2 pos (pm x) (pm y) (pm r):ℝ) ∧
    (p:ℝ)*A.c.re+2*B.c.re = (linear3 pos (pm x) (pm y) (pm r) (pm s):ℝ) ∧
    (p:ℝ)*A.d.re+2*B.d.re = (linear4 pos (pm x) (pm y) (pm r) (pm s) (pm t) (pm w) (pm q):ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := traces_of_kind hk
  simp only [collect,collected,Complex.add_re,mul_real]
  have ha : (data f).a.re = -(p:ℝ)/2 := by linarith
  have hb : ((data f).a^2).re = ((c pos:ℝ)-p)/2 := by linarith
  have hc : (data f).b.re = (if pos then 1 else 3)/2 := by linarith
  have hd : ((data f).a^3).re = ((if pos then 21 else 24)-(p:ℝ))/2 := by linarith
  have he : ((data f).a*(data f).b).re = (if pos then 4 else 3)/2 := by linarith
  have hf : (data f).e.re = (if pos then 10 else 13)/2 := by linarith
  have hg : ((data f).a^4).re = ((if pos then -46 else -90)-(p:ℝ))/2 := by linarith
  have hh : ((data f).a^2*(data f).b).re = (if pos then -17 else -33)/2 := by linarith
  have hi : ((data f).b^2).re = (if pos then -5 else -9)/2 := by linarith
  have hj : ((data f).a*(data f).e).re = (if pos then -15 else -29)/2 := by linarith
  have hl : (data f).d.re = (if pos then 3 else 6)/2 := by linarith
  simp only [ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hl]
  cases pos <;> norm_num [data,linear2,linear3,linear4,c]
  all_goals repeat' first | apply And.intro | ring

end StrictStability.Fold.Loss.Germ
