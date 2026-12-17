module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Finite tests for the three relations of a computation table. -/

namespace StrictStability

structure Table (B D : Type) where
  root : B → Prop
  next : B → B → Prop
  left : B → B → Prop
  right : B → B → Prop
  output : B → D

namespace Table

variable {B D : Type} (T : Table B D)

def Tests (z : ℕ → B) (j : ℕ) : Prop :=
  T.next (z j) (z (j+1)) ∧ T.left (z j) (z (2*j)) ∧ T.right (z j) (z (2*j+1))

def Solution (z : ℕ → B) : Prop := T.root (z 0) ∧ ∀ j, T.Tests z j

def Produces (a : ℕ → D) : Prop := ∃ z, T.Solution z ∧ ∀ j, T.output (z j) = a j

def Extends (w : List D) : Prop :=
  ∃ z, T.Solution z ∧ ∀ i : Fin w.length, T.output (z i) = w.get i

def Match (w : List D) (z : ℕ → B) (j : ℕ) : Prop :=
  ∀ d ∈ w[j]?, T.output (z j) = d

def Trial (w : List D) (n : ℕ) (z : ℕ → B) : Prop :=
  T.root (z 0) ∧ ∀ j < n, T.Tests z j ∧ T.Match w z j

private theorem closed_trial [Finite B] [TopologicalSpace B] [DiscreteTopology B]
    (w : List D) (n : ℕ) : IsClosed {z | T.Trial w n z} := by
  have aux (j : ℕ) : IsClosed {z : ℕ → B | T.Tests z j ∧ T.Match w z j} := by
    let s : Set (B × B × B × B) := {p | (T.next p.1 p.2.1 ∧ T.left p.1 p.2.2.1 ∧
      T.right p.1 p.2.2.2) ∧ ∀ d ∈ w[j]?, T.output p.1 = d}
    have hf : Continuous (fun z : ℕ → B => (z j, z (j+1), z (2*j), z (2*j+1))) := ((continuous_apply j).prodMk
      ((continuous_apply (j+1)).prodMk ((continuous_apply (2*j)).prodMk (continuous_apply (2*j+1)))))
    exact (isClosed_discrete s).preimage hf
  have hr : IsClosed {z : ℕ → B | T.root (z 0)} :=
    (isClosed_discrete {b | T.root b}).preimage (continuous_apply 0)
  rw [show {z | T.Trial w n z} = {z | T.root (z 0)} ∩
      ⋂ j, ⋂ _ : j < n, {z | T.Tests z j ∧ T.Match w z j} by
    ext z; simp [Trial]]
  exact hr.inter (isClosed_iInter fun j => isClosed_iInter fun _ => aux j)

/-- Infinite extendibility is equivalent to passing every finite search. -/
theorem extends_iff [Finite B] (w : List D) :
    T.Extends w ↔ ∀ n, ∃ z, T.Trial w n z := by
  constructor
  · rintro ⟨z, ⟨hr, ht⟩, hw⟩ n
    refine ⟨z, hr, fun j _ => ⟨ht j, ?_⟩⟩
    intro d hd
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hd
    exact hw ⟨j, hj⟩
  intro h
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  have hc := T.closed_trial w
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => {z | T.Trial w n z})
    (fun _ _ ht => ⟨ht.1, fun j hj => ht.2 j (Nat.lt_succ_of_lt hj)⟩) h (hc 0).isCompact hc
  have h' : ∀ n, T.Trial w n z := Set.mem_iInter.mp hz
  refine ⟨z, ⟨(h' 0).1, fun j => ((h' (j+1)).2 j (Nat.lt_succ_self _)).1⟩, fun i => ?_⟩
  exact ((h' (i+1)).2 i (Nat.lt_succ_self _)).2 (w.get i) (List.getElem?_eq_getElem i.isLt)

/-- Membership in the output set can also be tested on initial segments alone. -/
theorem produces_iff [Finite B] (a : ℕ → D) :
    T.Produces a ↔ ∀ n, T.Extends (List.ofFn fun i : Fin n => a i) := by
  constructor
  · rintro ⟨z, hz, ha⟩ n
    exact ⟨z, hz, fun i => by simp [ha]⟩
  intro h
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  let s : ℕ → Set (ℕ → B) := fun n => {z | T.Trial (List.ofFn fun i : Fin n => a i) n z}
  have hs (n : ℕ) (z : ℕ → B) : z ∈ s n ↔
      T.root (z 0) ∧ ∀ j < n, T.Tests z j ∧ T.output (z j) = a j := by
    simp only [s, Set.mem_ofPred_eq, Trial, Match]
    apply and_congr_right
    intro _
    exact forall_congr' fun j => forall_congr' fun hj => and_congr_right fun _ => by
      simp [hj]
  have hc (n : ℕ) : IsClosed (s n) := T.closed_trial _ _
  have hd (n : ℕ) : s (n+1) ⊆ s n := by
    intro z hz
    rw [hs] at hz ⊢
    exact ⟨hz.1, fun j hj => hz.2 j (Nat.lt_succ_of_lt hj)⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    hd (fun n => (T.extends_iff _).mp (h n) n) (hc 0).isCompact hc
  have hall (n : ℕ) := (hs n z).mp (Set.mem_iInter.mp hz n)
  exact ⟨z, ⟨(hall 0).1, fun j => ((hall (j+1)).2 j (Nat.lt_succ_self _)).1⟩,
    fun j => ((hall (j+1)).2 j (Nat.lt_succ_self _)).2⟩

end Table
end StrictStability

