module

public import StrictStability.ReaderEmission

@[expose] public section

namespace StrictStability.Reader

variable {d : ℕ} {B : Type} (T : Table B Bool) (read : (Fin d → Bool) → Option (Phase × B))

/-- Incidence and all letters of the concrete graph, including the master letter. -/
def source (e : Edge T read) := src e.val
def destination (e : Edge T read) := dst e.val
def words (i : Option (Track d)) (e : Edge T read) := emit i e.val

variable {T read}

theorem admissible_iff (x : ℤ → Edge T read) :
    Admissible (source T read) (destination T read) (words T read) x ↔
    Admissible src dst emit (fun i => (x i).val) := Iff.rfl

/-- The geometric input to the decoding direction involves only the reference signs.
The data codes and labels are then forced by the finite rules. -/
def SoundGeometry (d : ℕ) : Prop :=
  ∀ path : ℤ → RawEdge d, Admissible src dst emit path →
    (∀ n, (src (path n)).1 = 1 → typeA (path n)) →
    (∀ n, (src (path n)).1 = 3 → typeB (path n)) →
    (∀ n, typeA (path n) ∨ typeB (path n) ∨
      (typeC (path n) ∧ firstSign (path n) (.inl 4) = hy (path n))) →
    ∀ s : Samples path, (∀ n, s.X (n+1) = s.X n + deltaX (path n).1) →
      (∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) →
        ∃ c, Compatible c ∧ s.Geometry (layerAt c)

/-- Realization prescribes only the two coordinate positions tested by each raw edge.
No table or output map enters these conditions. -/
def PlacementGeometry (d : ℕ) : Prop :=
  ∀ code : ℕ → Fin d → Bool, ∃ path, Admissible src dst emit path ∧
    ∀ n j, layerAt third n = some j → Placement (path n) code j

theorem decode_path {S : ℕ → Prop} (hs : SoundGeometry d)
    (hout : ∀ a, T.Produces a → Table.Threshold S a) (x : ℤ → Edge T read)
    (hx : Admissible (source T read) (destination T read) (words T read) x) :
    Clock.ReaderMarks S (output T read ∘ x) := by
  let path := fun i => (x i).val
  have ha : Admissible src dst emit path := (admissible_iff x).mp hx
  obtain ⟨s,hX,hY⟩ := samples_of_admissible ha
  have legal (n : ℤ) : Allows T read (path n) (label T read (x n)) := Classical.choose_spec (x n).2
  have types (n : ℤ) : typeA (path n) ∨ typeB (path n) ∨
      (typeC (path n) ∧ firstSign (path n) (.inl 4) = hy (path n)) := by
    rcases (legal n).2.2 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_,_,he,_⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h,he⟩)
  obtain ⟨c,hc,hg⟩ := hs path ha (fun n => (legal n).1) (fun n => (legal n).2.1) types s hX hY
  obtain ⟨_,hcode⟩ := s.synchronize hg (fun n => ⟨_, legal n⟩)
  exact hcode.marks hc _ legal hout

theorem realize_path (hg : PlacementGeometry d) (cover : ∀ p, ∃ w, read w = some p)
    {a : ℕ → Bool} (ha : T.Produces a) :
    ∃ x, Admissible (source T read) (destination T read) (words T read) x ∧
      ∀ n j, layerAt third n = some j → output T read (x n) = a j := by
  obtain ⟨z,hz,ho⟩ := ha
  choose code hc using fun j => cover (Fin.ofNat 4 j, z j)
  obtain ⟨path,hp,hm⟩ := hg code
  have legal (i : ℤ) : ∃ p, Allows T read (path i) p := by
    obtain ⟨j,hj⟩ := third_regular i
    exact ⟨_, Placement.allows hz hc (hm i j hj)⟩
  let x : ℤ → Edge T read := fun i => ⟨path i, legal i⟩
  refine ⟨x, (admissible_iff x).mpr hp, fun n j hj => ?_⟩
  have he : label T read (x n) = (Fin.ofNat 4 j, z j) :=
    unique_label T read (path n) (Classical.choose_spec (x n).2) (Placement.allows hz hc (hm n j hj))
  rw [output, he]; exact ho j

/-- The threshold table on the concrete graph gives the reader required by the matrix construction. -/
theorem symbolic {S : ℕ → Prop} (hs : SoundGeometry d) (hg : PlacementGeometry d)
    (cover : ∀ p, ∃ w, read w = some p) (hout : ∀ a, T.Produces a ↔ Table.Threshold S a) :
    SymbolicReader (source T read) (destination T read) (words T read) (output T read) S := by
  refine ⟨fun i a => emit_pos i a.val, decode_path hs (fun a => (hout a).mp), ?_, ?_⟩
  · obtain ⟨x,hx,he⟩ := realize_path hg cover ((hout (fun _ => false)).mpr (.inl fun _ => rfl))
    refine ⟨x,hx,funext fun i => ?_⟩
    obtain ⟨j,hj⟩ := third_regular i
    exact he i j hj
  · intro n hn hs'
    let a := fun j => decide (n ≤ j)
    have ht : Table.Threshold S a := .inr ⟨n, hn, hs', fun j => by simp [a]⟩
    obtain ⟨x,hx,he⟩ := realize_path hg cover ((hout a).mpr ht)
    refine ⟨x, third n, hx, fun i => ?_⟩
    obtain ⟨j,hj⟩ := third_regular i
    rw [he _ _ hj]
    simpa [a] using third_compatible.layer_iff hj n

end StrictStability.Reader
