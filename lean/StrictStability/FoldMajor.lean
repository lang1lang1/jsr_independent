module

public import StrictStability.FoldRatio

@[expose] public section

/-! A coefficient majorant for formal power series, with radius 1/16. -/

noncomputable section
namespace StrictStability.Fold
open PowerSeries
variable {K : Type*} [NormedField K]

/-- The norm of multiplication by `f` on all finite truncations with weights `16⁻ⁱ`. -/
def Major (f : PowerSeries K) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (z : PowerSeries K) (n : ℕ) (M : ℝ), 0 ≤ M →
    (∀ i ≤ n, ‖coeff i z‖ ≤ M*16^i) → ‖coeff n (f*z)‖ ≤ c*M*16^n

namespace Major
variable {f g : PowerSeries K} {a b : ℝ}

theorem mono (h : Major f a) (hab : a ≤ b) : Major f b := by
  refine ⟨h.1.trans hab, fun z n M hM hz => (h.2 z n M hM hz).trans ?_⟩
  gcongr

theorem add (hf : Major f a) (hg : Major g b) : Major (f+g) (a+b) := by
  refine ⟨add_nonneg hf.1 hg.1, fun z n M hM hz => ?_⟩
  rw [add_mul, map_add, add_mul, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf.2 z n M hM hz) (hg.2 z n M hM hz))

theorem neg (hf : Major f a) : Major (-f) a := by
  refine ⟨hf.1, fun z n M hM hz => ?_⟩
  rw [neg_mul, map_neg, norm_neg]
  exact hf.2 z n M hM hz

theorem sub (hf : Major f a) (hg : Major g b) : Major (f-g) (a+b) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Major f a) (hg : Major g b) : Major (f*g) (a*b) := by
  refine ⟨mul_nonneg hf.1 hg.1, fun z n M hM hz => ?_⟩
  rw [mul_assoc, mul_assoc a]
  exact hf.2 _ _ _ (mul_nonneg hg.1 hM) fun i hi =>
    hg.2 z i M hM fun j hj => hz j (hj.trans hi)

theorem one : Major (1 : PowerSeries K) 1 := by
  refine ⟨zero_le_one, fun z n M hM hz => ?_⟩
  rw [one_mul, one_mul]
  exact hz _ le_rfl

theorem pow (hf : Major f a) (k : ℕ) : Major (f^k) (a^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem const (u : K) : Major (C u) ‖u‖ := by
  refine ⟨norm_nonneg _, fun z n M hM hz => ?_⟩
  rw [coeff_C_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz _ le_rfl) (norm_nonneg _)

theorem variableX : Major (X : PowerSeries K) (1/16) := by
  refine ⟨by norm_num, fun z n M hM hz => ?_⟩
  cases n with
  | zero => simp; positivity
  | succ n =>
    rw [coeff_succ_X_mul, pow_succ]
    exact (hz n (by omega)).trans (le_of_eq (by ring))

theorem zero : Major (0 : PowerSeries K) 0 := by
  exact ⟨le_rfl, fun _ _ _ _ _ => by simp⟩

theorem nat (n : ℕ) : Major (n : PowerSeries K) n := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact zero
  | succ n ih => simp only [Nat.cast_succ]; exact ih.add one

theorem coeff_bound (hf : Major f a) (n : ℕ) : ‖coeff n f‖ ≤ a*16^n := by
  have h := hf.2 1 n 1 zero_le_one (by
    intro i hi
    rw [coeff_one]
    split
    · subst i; simp
    · simp)
  simpa using h

end Major

def Close (f : PowerSeries K) (c : ℝ) : Prop := Major (f-1) c

namespace Close
variable {f g : PowerSeries K} {a b : ℝ}

theorem of_add (h : Major f a) : Close (1+f) a := by
  rw [Close, add_sub_cancel_left]; exact h

theorem mul (hf : Close f a) (hg : Close g b) : Close (f*g) (a*b+a+b) := by
  unfold Close at *
  rw [show f*g-1 = (f-1)*(g-1)+(f-1)+(g-1) by ring]
  exact ((hf.mul hg).add hf).add hg

theorem pow (hf : Close f a) (k : ℕ) : Close (f^k) ((1+a)^k-1) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Close, sub_self, sub_self]; exact Major.zero
  | succ k ih =>
    rw [pow_succ, pow_succ, show (1+a)^k*(1+a)-1 = ((1+a)^k-1)*a+((1+a)^k-1)+a by ring]
    exact ih.mul hf

theorem mono (hf : Close f a) (hab : a ≤ b) : Close f b := Major.mono hf hab

end Close

theorem quotient_bound {N D G : PowerSeries K} (hN : Close N (1/2)) (hD : Close D (1/2))
    (hD₀ : constantCoeff D = 1) (hG₀ : constantCoeff G = 1) (hG : D * G = N) (n : ℕ) :
    ‖coeff n G‖ ≤ 16^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; simp [hG₀]
    let z := G - C (coeff n G) * X^n
    have hz (i : ℕ) (hi : i ≤ n) : ‖coeff i z‖ ≤ 1*16^i := by
      rw [one_mul, show z = _ from rfl, map_sub, coeff_C_mul, coeff_X_pow]
      by_cases he : i = n
      · subst i; simp
      · rw [ite_eq_right he, mul_zero, sub_zero]; exact ih i (by omega)
    have ht : coeff n ((D-1)*z) = coeff n N - coeff n G := by
      unfold z
      rw [mul_sub, map_sub, sub_mul, one_mul, hG, map_sub, ← mul_assoc,
        show coeff n ((D-1)*C (coeff n G)*X^n) = 0 by
          have he := coeff_mul_X_pow ((D-1)*C (coeff n G)) n 0
          rw [zero_add, coeff_zero_eq_constantCoeff, map_mul constantCoeff, map_sub constantCoeff, hD₀, map_one constantCoeff, sub_self, zero_mul] at he
          exact he, sub_zero]
    have hq := Major.coeff_bound hN n
    rw [map_sub, coeff_one, ite_eq_right hn, sub_zero] at hq
    have hr := (show Major (D-1) (1/2) from hD).2 z n 1 zero_le_one hz
    rw [ht] at hr
    have hsum := norm_sub_le (coeff n N) (coeff n N - coeff n G)
    rw [sub_sub_cancel] at hsum
    linarith

end StrictStability.Fold



