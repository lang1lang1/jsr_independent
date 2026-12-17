module

public import StrictStability.Tracks
public import StrictStability.Completeness

@[expose] public section

/-! From symbolic marked paths to the rational decision problem. -/

noncomputable section
namespace StrictStability

variable {α V T ι : Type} [Fintype α] [Fintype V] [Nonempty V] [DecidableEq V] [Fintype T]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : Bool → Matrix ι ι ℝ}
  {src dst : α → V} {f : T → α → List Bool} {mark : α → Bool} {S : ℕ → Prop}

theorem SymbolicReader.matrices (h : SymbolicReader src dst f mark S)
    (hp : Recognizes F Fold.Paperfolding) :
    ∃ (k d : ℕ) (_ : NeZero k) (_ : NeZero d) (A : Fin k → Square d ℝ) (m : Fin k → Bool),
      (∀ a, RationalEntries (A a)) ∧ (∀ a i j, 0 ≤ A a i j) ∧
      (∃ C, 0 < C ∧ ProductBound A C) ∧ Reads A m S := by
  obtain ⟨z, hz, hz'⟩ := h.blank
  have : Nonempty α := ⟨z 0⟩
  obtain ⟨d, hd, D, hD⟩ := admissible_matrices src dst hp f h.nonempty
  let e := Fintype.equivFin α
  obtain ⟨C, hc, hb⟩ := hD.bounded
  refine ⟨Fintype.card α, d, ⟨Fintype.card_pos.ne'⟩, hd, D ∘ e.symm, mark ∘ e.symm,
    fun a => hD.rational _, fun a => hD.nonneg _,
    ⟨C, hc, fun w => by rw [word_map]; exact hb _⟩, ?_, ?_, ?_⟩
  · intro x hr hx
    exact h.sound _ (hD.sound _ (hr.map e.symm) ((extremal_map _ _ _).mp hx))
  · refine ⟨e ∘ z, (extremal_map _ _ _).mpr ?_, ?_⟩
    · simpa [Function.comp_def] using hD.complete z hz
    · simpa [Function.comp_def] using hz'
  · intro n hn hs
    obtain ⟨x,a,hx,hx'⟩ := h.realize n hn hs
    refine ⟨e ∘ x, a, (extremal_map _ _ _).mpr ?_, ?_⟩
    · simpa [Function.comp_def] using hD.complete x hx
    · simpa [Function.comp_def] using hx'

theorem SymbolicReader.matrixReader (h : SymbolicReader src dst f mark S)
    (hp : Recognizes F Fold.Paperfolding) : MatrixReader S := by
  obtain ⟨k,d,hk,hd,A,m,hq,_,hb,hr⟩ := h.matrices hp
  exact ⟨k,d,hk,hd,A,m,hq,hb,hr⟩

/-- The existential part of the paperfolding representation needed for the reduction. -/
def FoldingRepresentation : Prop :=
  ∃ F : Bool → Square 1764 ℝ, Recognizes F Fold.Paperfolding

/-- A finite labeled graph with a finite list of nonempty output tracks. -/
def HasSymbolicReader (S : ℕ → Prop) : Prop :=
  ∃ (α V T : Type) (_ : Fintype α) (_ : Fintype V) (_ : Nonempty V) (_ : Fintype T)
    (src dst : α → V) (f : T → α → List Bool) (mark : α → Bool), SymbolicReader src dst f mark S

theorem construction_of_symbolic (fold : FoldingRepresentation)
    (reader : ∀ S : ℕ → Prop, (REPred fun n => ¬ S n) → HasSymbolicReader S) : Construction := by
  classical
  obtain ⟨F, hF⟩ := fold
  refine construction_of_readers fun S hS => ?_
  obtain ⟨α,V,T,hα,hV,hv,hT,src,dst,f,mark,h⟩ := reader S hS
  exact h.matrixReader hF

theorem direct_reduction (fold : FoldingRepresentation)
    (reader : ∀ S : ℕ → Prop, (REPred fun n => ¬ S n) → HasSymbolicReader S) :
    ¬ OP00162 ∧ ∃ (d : ℕ) (_ : NeZero d) (A B C : Square d ℚ),
      ∀ δ : ℚ, 0 < δ → δ ≤ 1/2 → SigmaOneComplete (StableOn A B C δ) := by
  have h := construction_of_symbolic fold reader
  exact ⟨negative_of_construction h, fixed_complete_of_construction h⟩

end StrictStability
