module

public import StrictStability.ReaderGraph

@[expose] public section

namespace StrictStability.Reader

variable {d : ℕ} {B D : Type} {T : Table B D} {read : (Fin d → Bool) → Option (Phase × B)}

/-- Existence of a type A edge that compares the given pair of layers. -/
def Seen (path : ℤ → RawEdge d) (code : ℕ → Fin d → Bool) (test : RawEdge d → Prop)
    (j k : ℕ) : Prop :=
  ∃ n, typeA (path n) ∧ U (path n) = code j ∧ V (path n) = code k ∧ test (path n)

def neighborTest (e : RawEdge d) := firstSign e (.inl 3) ≠ hx e

def childTest (e : RawEdge d) := hy e = e.1.2 ∧ firstSign e (.inl 4) = !e.1.2

def Reads (e : RawEdge d) (word : Fin d → Bool) : Prop :=
  (typeA e ∧ U e = word) ∨ (typeB e ∧ V e = word) ∨ (typeC e ∧ U e = word)

variable {e : RawEdge d} {a : Phase × B}

theorem Allows.reads (h : Allows T read e a) {word : Fin d → Bool} (hw : Reads e word) :
    read word = some a := by
  unfold Allows at h
  unfold Reads at hw
  unfold typeA typeB typeC at hw h
  grind

theorem Allows.comparisons (h : Allows T read e a) (ha : typeA e) :
    (neighborTest e → ∃ b, read (V e) = some b ∧ compareNext T a b) ∧
    (childTest e → ∃ b, read (V e) = some b ∧ compareChild T a b) := by
  rcases h.2.2 with ⟨_, _, hn, hc⟩ | ⟨hb, _⟩ | ⟨hc, _⟩
  · exact ⟨hn, fun ht => hc ht.1 ht.2⟩
  · exact (Bool.noConfusion (ha.1.symm.trans hb.1))
  · exact (Bool.noConfusion (ha.2.symm.trans hc.1))

/-- A synchronized trajectory supplies one code per layer, the root event and
comparison witnesses. `none` is the possible zero of the master coordinate. -/
structure Synchronized (path : ℤ → RawEdge d) (code : ℕ → Fin d → Bool)
    (layer : ℤ → Option ℕ) : Prop where
  root : ∃ n, typeC (path n) ∧ (path n).1.1.1 = 2 ∧ U (path n) = code 0
  observed : ∀ n j, layer n = some j → Reads (path n) (code j)
  witnesses : Witnesses (Seen path code neighborTest) (Seen path code childTest)

variable {path : ℤ → RawEdge d} {code : ℕ → Fin d → Bool} {layer : ℤ → Option ℕ}

/-- Extract the entire infinite table and the output at each nonexceptional time,
using just the finite edge rules and the synchronized first signs. -/
theorem Synchronized.decode (hs : Synchronized path code layer) (lab : ℤ → Phase × B)
    (legal : ∀ n, Allows T read (path n) (lab n)) :
    ∃ z, T.Solution z ∧ (∀ j, read (code j) = some ((Fin.ofNat 4 j), z j)) ∧
      ∀ n j, layer n = some j → T.output (lab n).2 = T.output (z j) := by
  have hread (j : ℕ) : ∃ a, read (code j) = some a := by
    obtain ⟨n, ha, hu, _, _⟩ := hs.witnesses.one j
    exact ⟨lab n, (legal n).reads (Or.inl ⟨ha, hu⟩)⟩
  choose labelAt hlabel using hread
  have halign {n : ℤ} {j : ℕ} (h : Reads (path n) (code j)) : lab n = labelAt j :=
    Option.some.inj (((legal n).reads h).symm.trans (hlabel j))
  have hroot : (labelAt 0).1 = 0 ∧ T.root (labelAt 0).2 ∧ T.left (labelAt 0).2 (labelAt 0).2 := by
    obtain ⟨n, hc, hp, hu⟩ := hs.root
    rw [← halign (Or.inr (Or.inr ⟨hc, hu⟩))]
    rcases (legal n).2.2 with ⟨ha, _⟩ | ⟨hb, _⟩ | ⟨_, _, _, _, hr⟩
    · exact Bool.noConfusion (ha.2.symm.trans hc.1)
    · exact Bool.noConfusion (hb.2.symm.trans hc.2.1)
    · exact hr hp
  have hn (j k : ℕ) (h : Seen path code neighborTest j k) : compareNext T (labelAt j) (labelAt k) := by
    obtain ⟨n, ha, hu, hv, ht⟩ := h
    obtain ⟨b, hb, he⟩ := ((legal n).comparisons ha).1 ht
    rw [hv, hlabel] at hb
    rwa [halign (Or.inl ⟨ha, hu⟩), ← Option.some.inj hb] at he
  have hc (j k : ℕ) (h : Seen path code childTest j k) : compareChild T (labelAt j) (labelAt k) := by
    obtain ⟨n, ha, hu, hv, ht⟩ := h
    obtain ⟨b, hb, he⟩ := ((legal n).comparisons ha).2 ht
    rw [hv, hlabel] at hb
    rwa [halign (Or.inl ⟨ha, hu⟩), ← Option.some.inj hb] at he
  have checks : Checks T (fun j => (labelAt j).1) (fun j => (labelAt j).2)
      (Seen path code neighborTest) (Seen path code childTest) :=
    ⟨hroot.1, hroot.2.1, hroot.2.2, fun j k h => (hn j k h).1,
      fun j k h => (hn j k h).2, fun j k h => (hc j k h).1, fun j k h => (hc j k h).2⟩
  refine ⟨_, checks.solution hs.witnesses, fun j => ?_, fun n j hj => ?_⟩
  · rw [hlabel]
    exact congrArg some (Prod.ext (checks.phase_eq hs.witnesses j) rfl)
  · rw [halign (hs.observed n j hj)]



/-- At a type A site, the two extra comparisons can inspect only these nearby layers. -/
def Placement (e : RawEdge d) (codes : ℕ → Fin d → Bool) (j : ℕ) : Prop :=
  (e.1.1.1 = 1 → typeA e) ∧ (e.1.1.1 = 3 → typeB e) ∧
  ((typeA e ∧ U e = codes j ∧
      (neighborTest e → ∃ k, V e = codes k ∧ (k = j+1 ∨ k = j+2)) ∧
      (childTest e → ∃ k, V e = codes k ∧ (k = 2*j ∨ k = 2*j+1 ∨ k = 2*j+2))) ∨
    (typeB e ∧ V e = codes j) ∨
    (typeC e ∧ U e = V e ∧ U e = codes j ∧ firstSign e (.inl 4) = hy e ∧
      (e.1.1.1 = 2 → j = 0)))

/-- Every placement with these layer indices obeys the graph predicate. -/
theorem Placement.allows {z : ℕ → B} (hz : T.Solution z)
    (hc : ∀ j, read (code j) = some (Fin.ofNat 4 j, z j)) {j : ℕ} (h : Placement e code j) :
    Allows T read e (Fin.ofNat 4 j, z j) := by
  have check := checks_of_solution (neighbor := fun a b => b = a+1 ∨ b = a+2)
    (child := fun a b => b = 2*a ∨ b = 2*a+1 ∨ b = 2*a+2) hz
    (fun _ _ h => h) (fun _ _ h => h)
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨ha, hu, hn, hch⟩ | ⟨hb, hv⟩ | ⟨ht, he, hu, hf, hr⟩
  · refine Or.inl ⟨ha, hu ▸ hc j, ?_, ?_⟩
    · intro htest
      obtain ⟨k, hv, hk⟩ := hn htest
      exact ⟨_, hv ▸ hc k, check.step j k hk, check.next j k hk⟩
    · intro h₁ h₂
      obtain ⟨k, hv, hk⟩ := hch ⟨h₁,h₂⟩
      exact ⟨_, hv ▸ hc k, check.left j k hk, check.right j k hk⟩
  · exact Or.inr (Or.inl ⟨hb, hv ▸ hc j⟩)
  · refine Or.inr (Or.inr ⟨ht, he, hu ▸ hc j, hf, fun hp => ?_⟩)
    rw [hr hp]
    exact ⟨rfl, hz.1, (hz.2 0).2.1⟩

/-- Code assignments on a restricted phase-label set, with no spurious decoding. -/
theorem codebook (C : Set (Phase × B)) [Fintype C] (h : Fintype.card C ≤ 2^d) :
    ∃ (encode : C → Fin d → Bool) (decode : (Fin d → Bool) → Option (Phase × B)),
      ∀ w a, decode w = some a ↔ ∃ p : C, encode p = w ∧ p.val = a := by
  classical
  obtain ⟨enc⟩ : Nonempty (C ↪ (Fin d → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let decode := fun w => if he : ∃ p, enc p = w then some (Classical.choose he).val else none
  refine ⟨enc, decode, fun w a => ?_⟩
  unfold decode
  split
  · rename_i he
    constructor
    · intro h
      exact ⟨_, Classical.choose_spec he, Option.some.inj h⟩
    · rintro ⟨p, hp, rfl⟩
      rw [enc.injective ((Classical.choose_spec he).trans hp.symm)]
  · rename_i he
    exact ⟨(fun h => nomatch h), fun ⟨p, hp, _⟩ => (he ⟨p, hp⟩).elim⟩

end StrictStability.Reader

