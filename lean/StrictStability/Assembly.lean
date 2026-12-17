module

public import StrictStability.Structural
public import StrictStability.ReaderSound
public import StrictStability.Placement
public import StrictStability.FoldAllScales
public import StrictStability.SignedRecognition
public import StrictStability.PositiveRadius
public import StrictStability.Machine

@[expose] public section

/-! The threshold language, finite graph, and matrix reduction. -/

namespace StrictStability

namespace Reader

theorem full_codebook (B : Type) [Fintype B] :
    ∃ (d : ℕ) (read : (Fin d → Bool) → Option (Phase × B)), ∀ p, ∃ w, read w = some p := by
  classical
  let C : Set (Phase × B) := Set.univ
  obtain ⟨encode, read, he⟩ := codebook (d := Fintype.card C) C Nat.lt_two_pow_self.le
  exact ⟨_, read, fun p => ⟨encode ⟨p, Set.mem_univ _⟩, (he _ _).mpr ⟨⟨p, Set.mem_univ _⟩, rfl, rfl⟩⟩⟩

theorem of_table
    {B : Type} [Fintype B] {T : Table B Bool} {S : ℕ → Prop}
    (ht : ∀ a, T.Produces a ↔ Table.Threshold S a) : HasSymbolicReader S := by
  classical
  obtain ⟨d, read, hread⟩ := full_codebook B
  exact ⟨Edge T read, Vertex, Option (Track d), inferInstance, inferInstance, inferInstance,
    inferInstance, source T read, destination T read, words T read, output T read,
    symbolic (sound_geometry d) (placement_of_reference reference_path d) hread ht⟩

end Reader

/-- A finite synchronized reader for every co-enumerable set. -/
theorem symbolic_reader (S : ℕ → Prop) (hS : REPred fun n => ¬ S n) : HasSymbolicReader S := by
  obtain ⟨B, hB, T, hT⟩ := Table.Tape.threshold Table.Tape.compiler_bool hS
  let _ := Fintype.ofFinite B
  exact Reader.of_table hT

namespace Fold

theorem signed_expansion : ∃ J, Loss.Expansion false (Loss.losses Signed.minus 4) J :=
  Loss.Germ.Kind.expansion (show Loss.Germ.Kind false Signed.minus 4 from ⟨rfl,rfl⟩)

theorem positive_expansion : ∃ J, Loss.Expansion true (Loss.losses Herm.plus 3) J :=
  Loss.Germ.Kind.expansion (show Loss.Germ.Kind true Herm.plus 3 from ⟨rfl,rfl⟩)

/-- Theorem 2, simultaneously at all dyadic scales in the construction. -/
theorem paperfolding_pairs (k : ℕ) (hk : 100 ≤ k) :
    Signed.Properties k ∧ Positive.Family (1/2^k) := by
  obtain ⟨_,h₁⟩ := signed_expansion
  obtain ⟨_,h₂⟩ := positive_expansion
  exact ⟨Signed.recognition h₁ k hk,Positive.family h₂ k hk⟩

theorem folding_representation : FoldingRepresentation := by
  obtain ⟨_,h⟩ := positive_expansion
  exact Positive.representation h

end Fold

/-- Theorem 1: a rational affine pair on the entire real parameter interval. -/
theorem structural_construction : StructuralConstruction :=
  structural_of_symbolic Fold.folding_representation symbolic_reader

/-- One fixed pair works on every positive dyadic interval at zero. -/
theorem fixed_complete :
    ∃ (d : ℕ) (_ : NeZero d) (A B C : Square d ℚ), Structural A B C diverges ∧
      ∀ δ : ℚ, 0 < δ → δ ≤ 1/2 → SigmaOneComplete (StableOn A B C δ) :=
  fixed_structural_complete structural_construction

/-- No partial recursive procedure decides strict stability on all legal inputs. -/
theorem not_OP00162 : ¬ OP00162 :=
  negative_of_construction structural_construction.construction

end StrictStability
