module

public import StrictStability.Encoding

@[expose] public section

/-! The reduction from the critical set in the manuscript to the decision problem. -/

namespace StrictStability
open Nat.Partrec

def parameter (n : ℕ) : ℚ := 1 / (2 : ℚ) ^ (4 ^ n : ℕ)

theorem parameter_range (n : ℕ) : 0 < parameter n ∧ parameter n ≤ 1 / 2 := by
  unfold parameter
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) ?_⟩
  exact le_self_pow₀ (by norm_num) (by positivity)

theorem parameter_injective : Function.Injective parameter := by
  intro m n h
  unfold parameter at h
  simp only [one_div, inv_inj] at h
  exact (pow_right_strictMono₀ (by decide : 1 < (4 : ℕ))).injective
    ((pow_right_strictMono₀ (by norm_num : 1 < (2 : ℚ))).injective h)

def nonhalting (n : ℕ) : Prop := ¬ (Code.eval (Denumerable.ofNat Code n.pred) 0).Dom

theorem complement_re : REPred fun n => ¬ nonhalting n := by
  have h := (Code.eval_part.comp ((Primrec.ofNat Code).comp Primrec.pred).to_comp
    (Computable.const 0)).dom_re
  exact h.of_eq fun n => by simp [nonhalting]

theorem nonhalting_index (c : Code) : nonhalting (index c) ↔ ¬ (Code.eval c 0).Dom := by
  simp [nonhalting, index]

/-- The critical-set property needed from the direct construction. Only the positive
rational part of the parameter interval is needed for the reduction. -/
def Realizes {d : ℕ} (A B C : Square d ℚ) (S : ℕ → Prop) : Prop :=
  ∀ t : ℚ, 0 < t → t ≤ 1 / 2 →
    let r := radius (pencil ![A, B] ![0, C] t)
    r ≤ 1 ∧ (r = 1 ↔ ∃ n : ℕ, 0 < n ∧ S n ∧ t = parameter n)

/-- The specialization of the paper's Theorem 1 still needed for an unconditional result. -/
def Construction : Prop :=
  ∀ S : ℕ → Prop, (REPred fun n => ¬ S n) →
    ∃ (d : ℕ) (_ : NeZero d) (A B C : Square d ℚ), Realizes A B C S

theorem critical_iff_nonhalting {d : ℕ} (A B C : Square d ℚ)
    (h : Realizes A B C nonhalting) (c : Code) :
    radius (pencil ![A, B] ![0, C] (parameter (index c))) = 1 ↔ ¬ (Code.eval c 0).Dom := by
  obtain ⟨hp, hq⟩ := parameter_range (index c)
  rw [(h _ hp hq).2, ← nonhalting_index]
  constructor
  · rintro ⟨n, _, hn, he⟩
    rwa [parameter_injective he]
  · exact fun hc => ⟨index c, Nat.succ_pos _, hc, rfl⟩

theorem stable_iff_halts {d : ℕ} (A B C : Square d ℚ)
    (h : Realizes A B C nonhalting) (c : Code) :
    radius (pencil ![A, B] ![0, C] (parameter (index c))) < 1 ↔ (Code.eval c 0).Dom := by
  obtain ⟨hp, hq⟩ := parameter_range (index c)
  rw [lt_iff_le_and_ne, and_iff_right (h _ hp hq).1, ne_eq,
    critical_iff_nonhalting A B C h, not_not]

/-- Conditional on the manuscript's critical-set construction. -/
theorem negative_of_construction (build : Construction) : ¬ OP00162 := by
  obtain ⟨d, hd, A, B, C, h⟩ := build nonhalting complement_re
  let _ : NeZero d := hd
  let X : Fin 2 → Square d ℚ := ![A, B]
  let Y : Fin 2 → Square d ℚ := ![0, C]
  refine no_algorithm_of_reduction (instances X Y) (instances_primrec X Y).to_comp
    (fun c l i j => entry_den (X l i j) (Y l i j) (denominator_pos c)) ?_
  intro c
  rw [instances_decode]
  have ht : 1 / (denominator c : ℚ) = parameter (index c) := by
    simp [denominator, parameter]
  rw [ht]
  exact stable_iff_halts A B C h c

end StrictStability
