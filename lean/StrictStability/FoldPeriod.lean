module

public import StrictStability.FoldFourth

@[expose] public section

/-! Summation of local polynomial losses around a period. -/

namespace StrictStability.Fold.Loss

abbrev Word := ℕ → Bool

def d (x : Word) (i : ℕ) := x i == x (i+2)

def pairs (x : Word) (i : ℕ) := bit (d x i) * bit (d x (i+1))

def count (x : Word) (i : ℕ) := pairCount (d x i) (d x (i+1)) (d x (i+2))
  (d x (i+3)) (d x (i+4)) (d x (i+5))

def defect (x : Word) (i : ℕ) := bad (d x i) (d x (i+1)) (d x (i+2))
  (d x (i+3)) (d x (i+4)) (d x (i+5))

def V (pos : Bool) (x : Word) (i : ℕ) : ℤ := potential pos (d x i) (d x (i+1))
  (d x (i+2)) (d x (i+3)) (d x (i+4))

def U (pos : Bool) (x : Word) (i : ℕ) : ℤ := cubicPotential pos (x (i+5)) (x (i+6)) (d x (i+4))

def c (pos : Bool) : ℤ := if pos then 2 else 6

def second (pos : Bool) (x : Word) (i : ℕ) : ℤ :=
  c pos * (2 * pairs x (i+4) + (bit (d x (i+5)) - bit (d x (i+4))))

/-- The finite coefficient formulas and coarse bounds needed in the summation. -/
structure Coefficients (pos : Bool) (x : Word) (u v : ℕ → ℤ) : Prop where
  third : ∀ i, count x i = 0 → u i = cubic pos (x (i+6)) (x (i+7)) (d x (i+4)) (d x (i+5))
  fourth : ∀ i, count x i = 0 → v i = Loss.fourth pos (d x i) (d x (i+1)) (d x (i+2))
    (d x (i+3)) (d x (i+4)) (d x (i+5))
  lower3 : ∀ i, -(2*256^3) ≤ u i
  lower4 : ∀ i, -(2*256^4) ≤ v i

variable {x : Word} {p : ℕ} {pos : Bool} {u v : ℕ → ℤ}

private theorem telescopes (f : ℕ → ℤ) (hf : f p = f 0) :
    ∑ i ∈ Finset.range p, (f (i+1) - f i) = 0 := by
  rw [Finset.sum_range_sub, hf, sub_self]

private theorem shifted (f : ℕ → ℤ) (hf : ∀ i, f (p+i) = f i) (k : ℕ) :
    ∑ i ∈ Finset.range p, f (i+k) = ∑ i ∈ Finset.range p, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := telescopes (p := p) (fun i => f (i+k)) (by simp [hf])
    rw [Finset.sum_sub_distrib] at h
    simp only [Nat.add_right_comm _ 1 k] at h
    exact (sub_eq_zero.mp h).trans ih

private theorem periodic_d (hx : ∀ i, x (p+i) = x i) (i : ℕ) : d x (p+i) = d x i := by
  simp [d, add_assoc, hx]

theorem period_count (hx : ∀ i, x (p+i) = x i) :
    ∑ i ∈ Finset.range p, count x i = 5 * ∑ i ∈ Finset.range p, pairs x i := by
  have hp (i : ℕ) : pairs x (p+i) = pairs x i := by simp [pairs, add_assoc, periodic_d hx]
  have he (i : ℕ) : count x i = pairs x i + pairs x (i+1) + pairs x (i+2) +
      pairs x (i+3) + pairs x (i+4) := rfl
  simp only [he, Finset.sum_add_distrib, shifted _ hp]
  ring

theorem period_second (hx : ∀ i, x (p+i) = x i) (pos : Bool) :
    ∑ i ∈ Finset.range p, second pos x i = 2 * c pos * ∑ i ∈ Finset.range p, pairs x i := by
  have hp (i : ℕ) : pairs x (p+i) = pairs x i := by simp [pairs, add_assoc, periodic_d hx]
  have he := telescopes (p := p) (fun i => bit (d x (i+4))) (by simp [periodic_d hx])
  change ∑ i ∈ Finset.range p, (bit (d x (i+5)) - bit (d x (i+4))) = 0 at he
  simp only [second, ← Finset.mul_sum, Finset.sum_add_distrib, he, shifted _ hp]
  ring

theorem period_higher (hx : ∀ i, x (p+i) = x i) (h : Coefficients pos x u v) :
    -(2^26 * 5) * (∑ i ∈ Finset.range p, pairs x i) ≤ ∑ i ∈ Finset.range p, u i ∧
    2 * (∑ i ∈ Finset.range p, defect x i) - 2^34 * 5 * (∑ i ∈ Finset.range p, pairs x i) ≤
      ∑ i ∈ Finset.range p, v i := by
  have hU := telescopes (p := p) (U pos x) (by simp [U, hx, periodic_d hx])
  have hV := telescopes (p := p) (V pos x) (by simp [V, periodic_d hx, show d x p = d x 0 by
    simpa using periodic_d hx 0])
  constructor
  · have low (i : ℕ) : U pos x (i+1) - U pos x i - 2^26*count x i ≤ u i :=
      cubic_bound pos (d x i) (d x (i+1)) (d x (i+2)) (d x (i+3)) (d x (i+4))
        (x (i+5)) (x (i+6)) (x (i+7)) _ (h.third i) (h.lower3 i)
    have hl := Finset.sum_le_sum (s := Finset.range p) fun i _ => low i
    rw [Finset.sum_sub_distrib, hU, ← Finset.mul_sum, period_count hx] at hl
    linarith
  · have low (i : ℕ) : V pos x (i+1) - V pos x i + 2 * defect x i - 2^34*count x i ≤ v i :=
      fourth_bound pos (d x i) (d x (i+1)) (d x (i+2)) (d x (i+3)) (d x (i+4))
        (d x (i+5)) _ (h.fourth i) (h.lower4 i)
    have hl := Finset.sum_le_sum (s := Finset.range p) fun i _ => low i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hV, ← Finset.mul_sum,
      ← Finset.mul_sum, period_count hx] at hl
    linarith

noncomputable def polynomial (pos : Bool) (x : Word) (u v : ℕ → ℤ) (s : ℝ) (i : ℕ) :=
  s^2 * second pos x i + s^3 * u i + s^4 * v i

/-- The estimate holds for every period length. Adjacent equalities are paid for
by their quadratic loss, counting each in the five windows where it occurs. -/
theorem period_polynomial (hx : ∀ i, x (p+i) = x i) (h : Coefficients pos x u v)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2^200) :
    2 * s^4 * (∑ i ∈ Finset.range p, defect x i : ℤ) ≤
      ∑ i ∈ Finset.range p, polynomial pos x u v s i := by
  let N : ℤ := ∑ i ∈ Finset.range p, pairs x i
  let L : ℤ := ∑ i ∈ Finset.range p, defect x i
  have hN : 0 ≤ (N : ℝ) := by
    have hb (a : Bool) : 0 ≤ bit a := by cases a <;> decide
    have hn : 0 ≤ N := Finset.sum_nonneg fun i _ => mul_nonneg (hb _) (hb _)
    exact_mod_cast hn
  have hc : 2 ≤ (c pos : ℝ) := by cases pos <;> norm_num [c]
  obtain ⟨h₃, h₄⟩ := period_higher hx h
  have h₃' : -(2^26 * 5) * (N : ℝ) ≤ ∑ i ∈ Finset.range p, (u i : ℝ) := by exact_mod_cast h₃
  have h₄' : 2 * (L : ℝ) - 2^34 * 5 * (N : ℝ) ≤ ∑ i ∈ Finset.range p, (v i : ℝ) := by
    exact_mod_cast h₄
  have h₂ : ∑ i ∈ Finset.range p, (second pos x i : ℝ) = 2 * (c pos : ℝ) * (N : ℝ) := by
    exact_mod_cast period_second hx pos
  have hsmall : 0 ≤ 2*(c pos : ℝ) - 2^26*5*s - 2^34*5*s^2 := by
    have hs₁ : s ≤ 1 := by linarith
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  simp only [polynomial, Finset.sum_add_distrib, ← Finset.mul_sum, h₂]
  change 2*s^4*(L : ℝ) ≤ _
  linear_combination s^3 * h₃' + s^4 * h₄' + s^2 * (N : ℝ) * hsmall



theorem period_all_good (hx : ∀ i, x (p+i) = x i) (h : Coefficients pos x u v)
    (hg : ∀ i, defect x i = 0) (s : ℝ) :
    ∑ i ∈ Finset.range p, polynomial pos x u v s i = 0 := by
  have h₀ (i : ℕ) : count x i = 0 ∧ v i = V pos x (i+1) - V pos x i := by
    have hq := (certificate pos (d x i) (d x (i+1)) (d x (i+2)) (d x (i+3)) (d x (i+4))
      (d x (i+5))).2.1 (hg i)
    exact ⟨hq.1, (h.fourth i hq.1).trans hq.2⟩
  have hp : ∑ i ∈ Finset.range p, pairs x i = 0 := by
    have he := period_count hx
    simp only [fun i => (h₀ i).1, Finset.sum_const_zero] at he
    omega
  have hu (i : ℕ) : u i = U pos x (i+1) - U pos x i := by
    rw [h.third i (h₀ i).1]
    have hlast : ∀ a b c d e f : Bool,
        pairCount a b c d e f = 0 → bit e * bit f = 0 := by decide +kernel
    exact (cubic_certificate pos (x (i+5)) (x (i+6)) (x (i+7)) (d x (i+4))).1
      (hlast _ _ _ _ _ _ (h₀ i).1)
  have hU : ∑ i ∈ Finset.range p, u i = 0 := by
    simp only [hu]
    exact telescopes _ (by simp [U, hx, periodic_d hx])
  have hV : ∑ i ∈ Finset.range p, v i = 0 := by
    simp only [fun i => (h₀ i).2]
    exact telescopes _ (by simp [V, periodic_d hx, show d x p = d x 0 by simpa using periodic_d hx 0])
  simp only [polynomial, Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum,
    period_second hx, hp, hU, hV, mul_zero, Int.cast_zero, add_zero]

end StrictStability.Fold.Loss
