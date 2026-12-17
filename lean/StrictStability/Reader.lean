module

public import StrictStability.Table
public import Mathlib.Data.ZMod.Defs

@[expose] public section

/-! Recovering the table from the comparisons made by a synchronized reader. -/

namespace StrictStability.Reader

variable {B D : Type} (T : Table B D)

abbrev Phase := Fin 4

open scoped Fin.CommRing

def Step (r s : Phase) : Prop := s = r + 1 ∨ s = r + 2

private theorem triangle : ∀ r s t : Phase,
    Step r s → Step s t → Step r t → s = r + 1 ∧ t = s + 1 := by
  unfold Step
  decide

private theorem no_tail : ∀ r s t u : Phase,
    Step r s → Step r t → Step r u → Step s t → Step t u → False := by
  unfold Step
  decide

/-- The two type A tests, applied only when the associated signs request a comparison. -/
structure Checks (r : ℕ → Phase) (z : ℕ → B) (neighbor child : ℕ → ℕ → Prop) : Prop where
  phase : r 0 = 0
  root : T.root (z 0)
  self : T.left (z 0) (z 0)
  step : ∀ j k, neighbor j k → Step (r j) (r k)
  next : ∀ j k, neighbor j k → r k = r j + 1 → T.next (z j) (z k)
  left : ∀ j k, child j k → r k = 2 * r j → T.left (z j) (z k)
  right : ∀ j k, child j k → r k = 2 * r j + 1 → T.right (z j) (z k)

/-- The comparison witnesses supplied by varying the odd parts at a fixed layer. -/
structure Witnesses (neighbor child : ℕ → ℕ → Prop) : Prop where
  one : ∀ j, neighbor j (j+1)
  two_or_tail : ∀ j, neighbor j (j+2) ∨ ∀ k, j+3 ≤ k → neighbor j k
  even : ∀ j, 0 < j → child j (2*j)
  odd : ∀ j, child j (2*j+1)

variable {T} {r : ℕ → Phase} {z : ℕ → B} {neighbor child : ℕ → ℕ → Prop}

theorem Checks.distance_two (h : Checks T r z neighbor child) (w : Witnesses neighbor child)
    (j : ℕ) : neighbor j (j+2) := by
  rcases w.two_or_tail j with hh | hh
  · exact hh
  exact (no_tail (r j) (r (j+3)) (r (j+4)) (r (j+5))
    (h.step _ _ (hh _ le_rfl)) (h.step _ _ (hh _ (by omega))) (h.step _ _ (hh _ (by omega)))
    (h.step _ _ (w.one (j+3))) (h.step _ _ (w.one (j+4)))).elim

theorem Checks.successor (h : Checks T r z neighbor child) (w : Witnesses neighbor child)
    (j : ℕ) : r (j+1) = r j + 1 :=
  (triangle _ _ _ (h.step _ _ (w.one j)) (h.step _ _ (w.one (j+1)))
    (h.step _ _ (h.distance_two w j))).1

theorem Checks.phase_eq (h : Checks T r z neighbor child) (w : Witnesses neighbor child)
    (j : ℕ) : r j = (j : Fin 4) := by
  induction j with
  | zero => exact h.phase
  | succ j ih => rw [h.successor w, ih, Nat.cast_succ]

/-- The decoded labels satisfy all three table relations. -/
theorem Checks.solution (h : Checks T r z neighbor child) (w : Witnesses neighbor child) :
    T.Solution z := by
  refine ⟨h.root, fun j => ⟨h.next _ _ (w.one j) (h.successor w j), ?_, ?_⟩⟩
  · by_cases hj : j = 0
    · subst j; exact h.self
    exact h.left _ _ (w.even j (Nat.pos_of_ne_zero hj)) (by simp [h.phase_eq w])
  · exact h.right _ _ (w.odd j) (by simp [h.phase_eq w])

/-- In the realization the extra tests at distances two and `2*j+2` are harmless. -/
theorem checks_of_solution (hz : T.Solution z)
    (hn : ∀ j k, neighbor j k → k = j+1 ∨ k = j+2)
    (hc : ∀ j k, child j k → k = 2*j ∨ k = 2*j+1 ∨ k = 2*j+2) :
    Checks T (fun j => j) z neighbor child := by
  refine ⟨rfl, hz.1, (hz.2 0).2.1, ?_, ?_, ?_, ?_⟩
  · intro j k h
    rcases hn j k h with rfl | rfl <;> simp [Step]
  · intro j k h he
    rcases hn j k h with rfl | rfl
    · exact (hz.2 j).1
    · simp at he
  · intro j k h he
    rcases hc j k h with rfl | rfl | rfl
    · exact (hz.2 j).2.1
    · simp at he
    · simp at he
  · intro j k h he
    rcases hc j k h with rfl | rfl | rfl
    · simp at he
    · exact (hz.2 j).2.2
    · simp at he

end StrictStability.Reader


