module

public import StrictStability.Radius
public import StrictStability.Binary

@[expose] public section

/-! OP-00162 on explicitly serialized rational matrix lists. -/

open Nat.Partrec
open scoped Matrix.Norms.L2Operator

namespace StrictStability

abbrev Square (d : ℕ) (K : Type) := Matrix (Fin d) (Fin d) K

def value (q : Fraction) : ℚ :=
  (if q.1 then -(q.2.1 : ℚ) else (q.2.1 : ℚ)) / q.2.2

def rows {d : ℕ} (A : Square d Fraction) : List (List Fraction) :=
  List.ofFn fun i => List.ofFn fun j => A i j

def raw {d k : ℕ} (A : Fin k → Square d Fraction) : RawInput :=
  (d, List.ofFn fun l => rows (A l))

def serialize {d k : ℕ} (A : Fin k → Square d Fraction) : Input := writeInput (raw A)

noncomputable def radius {d k : ℕ} [NeZero k] (A : Fin k → Square d ℚ) : ℝ :=
  jsr fun i => (A i).map (fun x => (x : ℝ))

/-- A partial algorithm is required to halt and give the right Boolean on each valid
input. There is no requirement on malformed inputs. Neither dimension nor length is fixed. -/
def OP00162 : Prop :=
  ∃ f : Input →. Bool, Partrec f ∧
    ∀ (d k : ℕ) [NeZero d] [NeZero k] (A : Fin k → Square d Fraction),
      (∀ l i j, 0 < (A l i j).2.2) →
      ∃ answer ∈ f (serialize A), (answer = true ↔ radius (fun l => (A l).map value) < 1)

/-- A computable list of valid instances carrying the halting predicate refutes OP-00162. -/
theorem no_algorithm_of_reduction {d k : ℕ} [NeZero d] [NeZero k]
    (A : Code → Fin k → Square d Fraction)
    (hcomp : Computable fun c => serialize (A c))
    (hden : ∀ c l i j, 0 < (A c l i j).2.2)
    (hs : ∀ c, radius (fun l => (A c l).map value) < 1 ↔ (Code.eval c 0).Dom) :
    ¬ OP00162 := by
  classical
  rintro ⟨f, hf, spec⟩
  apply ComputablePred.halting_problem 0
  apply Computable.computablePred
  apply (hf.comp hcomp).of_eq_tot
  intro c
  obtain ⟨b, hb, h⟩ := spec d k (A c) (hden c)
  have he : decide (Code.eval c 0).Dom = b := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (h.trans (hs c)).symm
  rw [he]
  exact hb

/-- Every list has the same radius as any reindexing with the same set of matrices. -/
theorem radius_eq_of_range {d k l : ℕ} [NeZero k] [NeZero l]
    (A : Fin k → Square d ℚ) (B : Fin l → Square d ℚ)
    (h : Set.range A = Set.range B) : radius A = radius B := by
  apply jsr_range_eq
  let castM : Square d ℚ → Square d ℝ := fun M => M.map (fun x => (x : ℝ))
  change Set.range (castM ∘ A) = Set.range (castM ∘ B)
  rw [Set.range_comp, Set.range_comp, h]

end StrictStability
