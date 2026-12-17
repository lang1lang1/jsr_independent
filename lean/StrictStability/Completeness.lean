module

public import StrictStability.CompletenessSearch

@[expose] public section

/-! Completeness for one fixed rational pencil throughout all small dyadic intervals. -/

namespace StrictStability
open Certificate

private theorem re_exists_length {α : Type} [Primcodable α] (p : α → ℕ → Prop)
    (hp : PrimrecRel p) : REPred fun x => ∃ n, p x n := by
  classical
  have h : Partrec fun x => Nat.rfind fun n => Part.some (decide (p x n)) :=
    Partrec.rfind hp.decide.to_comp.partrec
  apply h.dom_re.of_eq
  intro x
  exact (Nat.rfind_dom (p := fun n => Part.some (decide (p x n)))).trans (by simp)

private theorem pr_interval (δ : ℚ) : PrimrecPred fun x => 0 < dyadicValue x ∧ dyadicValue x ≤ δ := by
  have h1 := pr_lt (Primrec.const (encodeQ 0)) pr_dyadic
  have h2 := pr_lt (Primrec.const (encodeQ δ)) pr_dyadic
  exact (h1.and h2.not).of_eq fun x => by simp [val_encodeQ]

variable {d : ℕ} [NeZero d] (A B C : Square d ℚ)

/-- An unbounded search over the primitive recursive row-sum tests. -/
theorem stable_on_re (δ : ℚ) : REPred (StableOn A B C δ) := by
  let X : Fin 2 → Square d ℚ := ![A,B]
  let Y : Fin 2 → Square d ℚ := ![0,C]
  let p := fun x n => (0 < dyadicValue x ∧ dyadicValue x ≤ δ) ∧ Check X Y x n
  have hp : PrimrecRel p := ((pr_interval δ).comp Primrec.fst).and (pr_check X Y)
  apply (re_exists_length p hp).of_eq
  intro x
  simp only [p, exists_and_left, check_iff, StableOn, X, Y, and_assoc]

/-- Positive instances are enumerable and every enumerable predicate on naturals reduces to them. -/
def SigmaOneComplete (Q : Dyadic → Prop) : Prop :=
  REPred Q ∧ ∀ p : ℕ → Prop, REPred p → ∃ f : ℕ → Dyadic, Computable f ∧ ∀ x, p x ↔ Q (f x)

theorem complete_on_interval (h : Realizes A B C diverges) {δ : ℚ} (hδ : 0 < δ) :
    SigmaOneComplete (StableOn A B C δ) := by
  refine ⟨stable_on_re A B C δ, fun p hp => ?_⟩
  obtain ⟨f, hf, _, he⟩ := hard_on_interval A B C h hδ p hp
  exact ⟨f, hf.to_comp, he⟩

/-- The matrices are fixed before the endpoint of the interval is chosen. -/
theorem fixed_complete_of_construction (build : Construction) :
    ∃ (d : ℕ) (_ : NeZero d) (A B C : Square d ℚ),
      ∀ δ : ℚ, 0 < δ → δ ≤ 1/2 → SigmaOneComplete (StableOn A B C δ) := by
  obtain ⟨d, hd, A, B, C, h⟩ := build diverges diverges_complement_re
  exact ⟨d, hd, A, B, C, fun _ hδ _ => complete_on_interval A B C h hδ⟩

end StrictStability

