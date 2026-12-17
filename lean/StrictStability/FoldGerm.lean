module

public import StrictStability.FoldExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-! Fourth order calculations on the positive real parameter interval. -/

noncomputable section
namespace StrictStability.Fold.Loss.Germ

abbrev Parameter := {s : ℝ // Small s}

theorem small_le (s : Parameter) : s.val ≤ 1 := by linarith [s.property.2]

def bounded : Subring (Parameter → ℂ) where
  carrier := {f | ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C}
  add_mem' := by
    rintro f g ⟨c,h⟩ ⟨d,k⟩
    exact ⟨c+d, fun s => (norm_add_le ..).trans (add_le_add (h s) (k s))⟩
  zero_mem' := ⟨0, fun _ => (norm_zero).le⟩
  neg_mem' := by
    rintro f ⟨c,h⟩
    exact ⟨c,fun s => (norm_neg _).le.trans (h s)⟩
  one_mem' := ⟨1, fun _ => (norm_one).le⟩
  mul_mem' := by
    rintro f g ⟨c,h⟩ ⟨d,k⟩
    exact ⟨c*d,fun s => (norm_mul _ _).le.trans (mul_le_mul (h s) (k s) (norm_nonneg _) ((norm_nonneg _).trans (h s)))⟩

abbrev B := ↥bounded

def eval (s : Parameter) : B →+* ℂ := (Pi.evalRingHom (fun _ : Parameter => ℂ) s).comp bounded.subtype

def negligible : Ideal B where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖eval s f‖ ≤ C*s.val^5}
  zero_mem' := ⟨0,le_rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨c,hc,h⟩ ⟨d,hd,k⟩
    refine ⟨c+d,add_nonneg hc hd,fun s => ?_⟩
    rw [map_add, add_mul]; exact (norm_add_le ..).trans (add_le_add (h s) (k s))
  smul_mem' := by
    rintro f g ⟨c,hc,h⟩
    obtain ⟨d,k⟩ := f.property
    refine ⟨|d| * c,by positivity,fun s => ?_⟩
    rw [smul_eq_mul, map_mul, norm_mul, mul_assoc]
    exact mul_le_mul ((k s).trans (le_abs_self _)) (h s) (norm_nonneg _) (abs_nonneg _)

abbrev R := B ⧸ negligible
abbrev cls : B →+* R := Ideal.Quotient.mk negligible

def const : ℂ →+* B where
  toFun a := ⟨fun _ => a, ‖a‖, fun _ => le_rfl⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev cplx : ℂ →+* R := cls.comp const

def param : B := ⟨fun s => s.val, 1, by
  intro s; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos s.property.1]; exact small_le s⟩

abbrev z := cls param

@[simp] theorem eval_const (s : Parameter) (a : ℂ) : eval s (const a) = a := rfl
@[simp] theorem eval_param (s : Parameter) : eval s param = (s.val : ℂ) := rfl

theorem fifth : z^5 = 0 := by
  rw [z, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨1,zero_le_one,fun s => ?_⟩
  rw [map_pow, eval_param, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s.property.1, one_mul]

theorem zero_of_bound {f : B} {k : ℕ} (hk : 5 ≤ k) (c : ℝ)
    (h : ∀ s, ‖eval s f‖ ≤ c*s.val^k) : cls f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨|c|,abs_nonneg _,fun s => (h s).trans ?_⟩
  exact mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one s.property.1.le (small_le s) hk)
    (pow_nonneg s.property.1.le _) (abs_nonneg _)

theorem close {f g : B} (h : cls f = cls g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖eval s f - eval s g‖ ≤ C*s.val^5 := by
  obtain ⟨c,hc,hc'⟩ := (Ideal.Quotient.eq.mp h : f-g ∈ negligible)
  exact ⟨c,hc,fun s => by rw [← map_sub]; exact hc' s⟩

theorem ext {f g : B} (h : ∀ s, eval s f = eval s g) : f = g := Subtype.ext (funext h)

end StrictStability.Fold.Loss.Germ
