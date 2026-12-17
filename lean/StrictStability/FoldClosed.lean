module

public import StrictStability.FoldHierarchy

@[expose] public section

/-! The alternating-half decomposition passes to the closure of the folding family. -/

namespace StrictStability.Fold

private theorem closed_alternates (r : ℤ) : IsClosed {x : Signs | Alternates x r} := by
  have h (i : ℤ) : IsClosed {x : Signs | ¬ hit x i} := by
    have hc : Continuous (fun x : Signs => (x i,x (i+2))) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact (isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage hc
  simp only [Alternates, Set.ofPred_forall]
  exact isClosed_iInter fun i => h _

theorem isClosed_paperfolding : IsClosed {x : Signs | Paperfolding x} := by
  let X := {x : Signs | Paperfolding x}
  let child (r : ℤ) := {x : Signs | Alternates x r ∧ retained x r ∈ closure X}
  have hc (r : ℤ) : IsClosed (child r) := by
    have ht : Continuous (fun x : Signs => retained x r) := continuous_pi fun _ => continuous_apply _
    exact (closed_alternates r).inter (isClosed_closure.preimage ht)
  have hs : X ⊆ child 0 ∪ child 1 := by
    intro x hx
    obtain ⟨r,hr,ha,hp⟩ := Paperfolding.peel hx
    rcases hr with rfl | rfl
    · exact Or.inl ⟨ha,subset_closure hp⟩
    · exact Or.inr ⟨ha,subset_closure hp⟩
  have hd := closure_minimal hs ((hc 0).union (hc 1))
  apply isClosed_of_closure_subset
  intro x hx
  refine paperfolding_of_descent (fun y => y ∈ closure X) ?_ hx
  intro y hy
  rcases hd hy with h | h
  · exact ⟨0,Or.inl rfl,h⟩
  · exact ⟨1,Or.inr rfl,h⟩

end StrictStability.Fold
