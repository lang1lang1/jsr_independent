module

public import StrictStability.ReaderSound
public import StrictStability.Placement

@[expose] public section

/-! A reader for an arbitrary output alphabet and a restricted set of phase-label pairs. -/

namespace StrictStability.Reader
noncomputable section

variable {B D : Type} {d : ℕ} (T : Table B D) (C : Set (Phase × B))

def Restricted (z : ℕ → B) := T.Solution z ∧ ∀ j, (Fin.ofNat 4 j,z j) ∈ C

def Tracks (read : (Fin d → Bool) → Option (Phase × B)) (x : ℤ → Edge T read) :=
  Admissible src dst emit (fun n => (x n).val)

def ReaderGraph (read : (Fin d → Bool) → Option (Phase × B)) : Prop :=
  (∀ x : ℤ → Edge T read, Tracks T read x →
    ∃ z c, Restricted T C z ∧ Compatible c ∧ ∀ n j, layerAt c n = some j →
      output T read (x n) = T.output (z j)) ∧
  (∀ z, Restricted T C z → ∃ x : ℤ → Edge T read, Tracks T read x ∧
    ∀ n j, layerAt third n = some j → output T read (x n) = T.output (z j))

/-- The reader uses only the range of its decoder. -/
theorem readerGraph_of_range (read : (Fin d → Bool) → Option (Phase × B))
    (hr : ∀ a, a ∈ C ↔ ∃ w, read w = some a) : ReaderGraph T C read := by
  constructor
  · intro x hx
    let path := fun n => (x n).val
    have ha : Admissible src dst emit path := hx
    obtain ⟨s,hX,hY⟩ := samples_of_admissible ha
    have legal (n : ℤ) : Allows T read (path n) (label T read (x n)) := Classical.choose_spec (x n).2
    have types (n : ℤ) : typeA (path n) ∨ typeB (path n) ∨
        (typeC (path n) ∧ firstSign (path n) (.inl 4) = hy (path n)) := by
      rcases (legal n).2.2 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_,_,he,_⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨h,he⟩)
    obtain ⟨c,hc,hg⟩ := sound_geometry d path ha (fun n => (legal n).1)
      (fun n => (legal n).2.1) types s hX hY
    obtain ⟨code,hcode⟩ := s.synchronize hg (fun n => ⟨_, legal n⟩)
    obtain ⟨z,hz,hd,ho⟩ := hcode.decode _ legal
    refine ⟨z,c,⟨hz,fun j => ?_⟩,hc,ho⟩
    exact (hr _).mpr ⟨_,hd j⟩
  · rintro z ⟨hz,hm⟩
    choose code hc using fun j => (hr _).mp (hm j)
    obtain ⟨path,hp,hs⟩ := placement_of_reference reference_path d code
    have legal (n : ℤ) : ∃ p, Allows T read (path n) p := by
      obtain ⟨j,hj⟩ := third_regular n
      exact ⟨_,Placement.allows hz hc (hs n j hj)⟩
    let x : ℤ → Edge T read := fun n => ⟨path n,legal n⟩
    refine ⟨x,hp,fun n j hj => ?_⟩
    have he : label T read (x n) = (Fin.ofNat 4 j,z j) :=
      unique_label T read (path n) (Classical.choose_spec (x n).2) (Placement.allows hz hc (hs n j hj))
    rw [output,he]

theorem restricted_graph [Fintype C] (h : Fintype.card C ≤ 2^d) :
    ∃ read : (Fin d → Bool) → Option (Phase × B), ReaderGraph T C read := by
  obtain ⟨encode,read,hr⟩ := codebook C h
  refine ⟨read,readerGraph_of_range T C read ?_⟩
  intro a
  constructor
  · intro ha
    exact ⟨_,(hr _ _).mpr ⟨⟨a,ha⟩,rfl,rfl⟩⟩
  · rintro ⟨w,hw⟩
    obtain ⟨p,_,he⟩ := (hr _ _).mp hw
    exact he ▸ p.property

/-- The cardinalities, word lengths and two directions of the reader lemma. -/
theorem reader_lemma [Fintype C] (h : Fintype.card C ≤ 2^d) :
    ∃ read : (Fin d → Bool) → Option (Phase × B), ReaderGraph T C read ∧
      Fintype.card Vertex = 8 ∧ Fintype.card (Option (Track d)) = 6+2*d ∧
      Nat.card (Edge T read) ≤ 8 * 2^(26 + 5*d) ∧
      (∀ (e : Edge T read) (i : Option (Track d)),
        1 ≤ (emit i e.val).length ∧ (emit i e.val).length ≤ 8) ∧
      ∀ e : Edge T read, (∑ i : Option (Track d), (emit i e.val).length) ≤ 26+5*d := by
  classical
  obtain ⟨read,hr⟩ := restricted_graph T C h
  refine ⟨read,hr,by decide,?_,?_,?_,?_⟩
  · rw [Fintype.card_option,add_comm,track_count]
  · rw [Nat.card_eq_fintype_card]; exact edge_bound T read
  · rintro e (_|i)
    · exact ⟨le_rfl,by change 1 ≤ 8; decide⟩
    · rw [emit_length]; exact lengths _ _
  · intro e
    rw [Fintype.sum_option]
    simp only [emit_length]
    exact length_bound _ _

end
end StrictStability.Reader
