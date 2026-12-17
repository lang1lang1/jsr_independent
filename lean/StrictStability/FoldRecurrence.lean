module

public import StrictStability.FoldWindows
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory Filter
namespace StrictStability.Fold

def shiftOne (x : Signs) : Signs := fun i => x (i+1)

theorem shift_block (x : Signs) (i : ℤ) (m n : ℕ) :
    block (shiftOne^[m] x) i n = block x (i+m) n := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have he (y : Signs) : block (shiftOne y) i n = block y (i+1) n := by
      apply block_eq_iff.mpr
      intro k _
      simp [shiftOne,add_right_comm i]
    rw [he,ih,Nat.cast_succ,show i+1+m = i+(m+1) by omega]

/-- Each finite coordinate cylinder is visited at arbitrarily large forward times. -/
theorem ae_repeats (μ : Measure Signs) [IsProbabilityMeasure μ] (h : MeasurePreserving shiftOne μ μ) :
    ∀ᵐ x ∂μ, Repeats x := by
  have hr (i : ℤ) (n : ℕ) (w : Fin n → Bool) :
      ∀ᵐ x ∂μ, (fun k : Fin n => x (i+k.val)) = w →
        ∃ᶠ m in atTop, (fun k : Fin n => (shiftOne^[m] x) (i+k.val)) = w := by
    have hm : Measurable (fun x : Signs => fun k : Fin n => x (i+k.val)) :=
      measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    exact h.conservative.ae_mem_imp_frequently_image_mem
      ((measurableSet_singleton w).preimage hm).nullMeasurableSet
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun n => ae_all_iff.mpr (hr i n)))] with x hx
  intro i n j
  obtain ⟨m,hm,he⟩ := frequently_atTop.mp (hx i n _ rfl) (j-i).toNat
  refine ⟨i+m, by omega,?_⟩
  rw [← shift_block]
  exact congrArg List.ofFn he

end StrictStability.Fold

