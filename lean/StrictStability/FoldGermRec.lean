module

public import StrictStability.FoldGermKernel

@[expose] public section

/-! The normalized last-letter recurrence modulo terms of order five. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ

/-- `p i` is the product of letters `i+1` and `i+2`; `D n` and `H n` are
`1-F n / F (n-1)` and `F (n-1) / F n`, respectively. -/
structure Law (u : Data) (p : ℕ → ℂ) (D H : ℕ → R) : Prop where
  unit : ∀ n, (1-D n)*H n = 1
  signs : ∀ n, p n ^ 2 = 1
  small : ∀ n, z^4 * D n = 0
  first : ∀ n, z^3 * D (n+2) = z^4 * cplx u.a * cplx (p n) * H (n+1)
  second : ∀ n, z^2 * D (n+4) =
    z^3 * cplx u.a * cplx (p (n+2)) * H (n+3) +
    z^4 * cplx u.b * cplx (p (n+2)) * cplx (p n) * H (n+3)*H (n+2)*H (n+1)
  third : ∀ n, z * D (n+6) =
    (z^2 * cplx u.a + z^4 * cplx u.e) * cplx (p (n+4)) * H (n+5) +
    z^3 * cplx u.b * cplx (p (n+4)) * cplx (p (n+2)) * H (n+5)*H (n+4)*H (n+3)
  fourth : ∀ n, D (n+8) =
    (z * cplx u.a + z^3 * cplx u.e) * cplx (p (n+6)) * H (n+7) +
    (z^2 * cplx u.b + z^4 * cplx u.a * cplx u.e) * cplx (p (n+6)) * cplx (p (n+4)) *
      H (n+7)*H (n+6)*H (n+5) +
    z^4 * cplx u.d * cplx (p (n+6)) * cplx (p (n+4)) * cplx (p (n+2)) * cplx (p n) *
      H (n+7)*H (n+6)*H (n+5)*H (n+4)*H (n+3)*H (n+2)*H (n+1)

structure Four where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

def Four.value (x : Four) : R := cplx x.a * z + cplx x.b * z^2 + cplx x.c * z^3 + cplx x.d * z^4

def Four.logSeries (x : Four) : Four :=
  ⟨x.a, x.b+x.a^2/2, x.c+x.a*x.b+x.a^3/3, x.d+x.a*x.c+x.b^2/2+x.a^2*x.b+x.a^4/4⟩

end StrictStability.Fold.Loss.Germ
