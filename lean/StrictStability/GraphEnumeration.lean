module

public import StrictStability.RestrictedReader

@[expose] public section

/-! Finite codebooks and enumeration of the labeled edges of a reader. -/

namespace StrictStability.Reader

variable {B D : Type} {d : ℕ} (T : Table B D)

/-- The bits of a codeword give the index in the list of allowed pairs. -/
def readBook (book : List (Phase × B)) (w : Fin d → Bool) : Option (Phase × B) :=
  book[(finFunctionFinEquiv (fun i => finTwoEquiv.symm (w i))).val]?

theorem readBook_range (book : List (Phase × B)) (h : book.length ≤ 2^d) (a : Phase × B) :
    a ∈ book ↔ ∃ w : Fin d → Bool, readBook book w = some a := by
  constructor
  · intro ha
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hi
    let j : Fin (2^d) := ⟨i,hlt.trans_le h⟩
    refine ⟨fun k => finTwoEquiv (finFunctionFinEquiv.symm j k),?_⟩
    simpa only [readBook,Equiv.symm_apply_apply,Equiv.apply_symm_apply,j] using hi
  · rintro ⟨w,hw⟩
    unfold readBook at hw
    exact List.mem_of_getElem? hw

theorem readBook_graph (book : List (Phase × B)) (h : book.length ≤ 2^d) :
    ReaderGraph (d := d) T {a | a ∈ book} (readBook book) :=
  readerGraph_of_range T _ _ (readBook_range book h)

variable (read : (Fin d → Bool) → Option (Phase × B))

def candidate (e : RawEdge d) : Option (Phase × B) :=
  if e.1.2 = false ∧ q e = true then read (V e) else read (U e)

private theorem candidate_eq (e : RawEdge d) (a : Phase × B) (ha : Allows T read e a) :
    candidate read e = some a := by
  unfold candidate
  rcases ha.2.2 with ⟨ht,hu,_⟩ | ⟨ht,hv⟩ | ⟨ht,_,hu,_⟩
  · simp [ht.1,hu]
  · simp [ht.1,ht.2,hv]
  · simp [ht.2.1,hu]

def checkSome {α : Type} (o : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ b, o = some b ∧ P b) := by
  cases o with
  | none => exact isFalse (by simp)
  | some a => exact decidable_of_iff (P a) (by simp)

variable [DecidableEq B] [DecidablePred T.root] [DecidableRel T.next]
  [DecidableRel T.left] [DecidableRel T.right]

instance allowsDecidable (e : RawEdge d) (a : Phase × B) :
    Decidable (Allows T read e a) := by
  letI : DecidablePred (compareNext T a) := fun b => by
    unfold compareNext Step
    infer_instance
  letI : DecidablePred (compareChild T a) := fun b => by
    unfold compareChild
    infer_instance
  letI := checkSome (read (V e)) (compareNext T a)
  letI := checkSome (read (V e)) (compareChild T a)
  unfold Allows typeA typeB typeC
  infer_instance

/-- Only the candidate decoded on the selected axis needs to be tested. -/
def edgeLabel (e : RawEdge d) : Option (Phase × B) :=
  (candidate read e).bind fun a => if Allows T read e a then some a else none

theorem edgeLabel_eq_some (e : RawEdge d) (a : Phase × B) :
    edgeLabel T read e = some a ↔ Allows T read e a := by
  rw [edgeLabel,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b,_,hb⟩
    split at hb
    · exact Option.some.inj hb ▸ ‹Allows T read e b›
    · contradiction
  · intro ha
    exact ⟨a,candidate_eq T read e a ha,ite_eq_left ha⟩

def labeledPairs {X Y : Type} [Fintype X] (f : X → Option Y) : Finset (X × Y) :=
  Finset.univ.filterMap (fun e => (f e).map (Prod.mk e)) (by
    intro e e' p hp hp'
    rw [Option.mem_def] at hp hp'
    obtain ⟨a,_,ha⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨b,_,hb⟩ := Option.map_eq_some_iff.mp hp'
    exact congrArg Prod.fst (ha.trans hb.symm))

private theorem mem_labeledPairs {X Y : Type} [Fintype X] (f : X → Option Y) (e : X) (a : Y) :
    (e,a) ∈ labeledPairs f ↔ f e = some a := by
  rw [labeledPairs,Finset.mem_filterMap]
  constructor
  · rintro ⟨e',_,he⟩
    obtain ⟨b,hb,heq⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact hb
  · intro ha
    exact ⟨e,Finset.mem_univ _,by simp [ha]⟩

/-- Parallel edges retain their full emitted words, not just the source and target. -/
def enumerateEdges : Finset (RawEdge d × Phase × B) :=
  labeledPairs (edgeLabel T read)

theorem mem_enumerateEdges (e : RawEdge d) (a : Phase × B) :
    (e,a) ∈ enumerateEdges T read ↔ Allows T read e a :=
  (mem_labeledPairs (edgeLabel T read) e a).trans (edgeLabel_eq_some T read e a)

/-- The enumeration is the graph of the original label function on legal edges. -/
theorem enumerateEdges_spec (e : RawEdge d) (a : Phase × B) :
    (e,a) ∈ enumerateEdges T read ↔ ∃ x : Edge T read, x.val = e ∧ label T read x = a := by
  rw [mem_enumerateEdges]
  constructor
  · intro ha
    let x : Edge T read := ⟨e,a,ha⟩
    exact ⟨x,rfl,unique_label T read e (Classical.choose_spec x.2) ha⟩
  · rintro ⟨x,rfl,rfl⟩
    exact Classical.choose_spec x.2

end StrictStability.Reader
