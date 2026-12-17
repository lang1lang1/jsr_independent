module

public import StrictStability.Periodic
public import StrictStability.FoldHierarchy

@[expose] public section

namespace StrictStability.Fold

/-- An extremal word forces the radius to be one; an exceptional finite
product would yield a periodic paperfolding by repetition. -/
theorem folding_radius {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Bool → Matrix ι ι ℝ}
    (hb : ∃ C, 0 < C ∧ ProductBound A C) (he : ∃ x, Extremal A x)
    (hs : ∀ x, Repeats x → Extremal A x → Paperfolding x) :
    jsr A = 1 ∧ ∀ w : List Bool, w ≠ [] → StrictlySchur (wordProd A w) := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨x,c,hc,hx⟩ := he
  have ha := allDecay_of_no_periodic A hC hb fun y hr hy p hp =>
    (hs y hr.recurrent hy).aperiodic p hp
  exact ⟨critical_of_long_products A hC hb hc (fun n => ⟨block x 0 n,by simp,hx _ _⟩),
    fun w hw => (ha w hw).strictlySchur⟩

end StrictStability.Fold
