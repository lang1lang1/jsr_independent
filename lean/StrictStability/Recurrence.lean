module

public import StrictStability.Radius

@[expose] public section

/-! Compactness and bounded gaps for two-sided words over a finite alphabet. -/

open Set
namespace StrictStability

variable {α : Type*}

def block (x : ℤ → α) (i : ℤ) (n : ℕ) : List α :=
  List.ofFn fun j : Fin n => x (i + j.val)

@[simp] theorem block_length (x : ℤ → α) (i : ℤ) (n : ℕ) : (block x i n).length = n :=
  List.length_ofFn

theorem block_add (x : ℤ → α) (i : ℤ) (n m : ℕ) :
    block x i (n + m) = block x i n ++ block x (i + n) m := by
  unfold block
  rw [List.ofFn_add]
  simp [Fin.val_natAdd, add_assoc]

def translate (x : ℤ → α) (j : ℤ) : ℤ → α := fun k => x (j + k)

theorem block_translate (x : ℤ → α) (j i : ℤ) (n : ℕ) :
    block (translate x j) i n = block x (j + i) n := by
  simp [block, translate, add_assoc]

def UniformlyRecurrent (x : ℤ → α) : Prop :=
  ∀ (i : ℤ) (n : ℕ), ∃ L : ℕ, ∀ j : ℤ, ∃ k : ℤ,
    j ≤ k ∧ k ≤ j + L ∧ block x k n = block x i n

theorem UniformlyRecurrent.recurrent {x : ℤ → α} (h : UniformlyRecurrent x)
    (i : ℤ) (n : ℕ) (j : ℤ) : ∃ k ≥ j, block x k n = block x i n := by
  obtain ⟨_, H⟩ := h i n
  obtain ⟨k, hk, _, he⟩ := H j
  exact ⟨k, hk, he⟩

section Topology
variable [TopologicalSpace α] [DiscreteTopology α] [Finite α]

omit [Finite α] in
private theorem clopen_block (i : ℤ) (n : ℕ) (P : List α → Prop) :
    IsClopen {x : ℤ → α | P (block x i n)} := by
  let f : (ℤ → α) → Fin n → α := fun x j => x (i + j.val)
  have hc : Continuous f := continuous_pi fun _ => continuous_apply _
  have hd : IsClopen {u : Fin n → α | P (List.ofFn u)} := ⟨isClosed_discrete _,
    isOpen_discrete _⟩
  exact hd.preimage hc

private theorem minimal_shift (X : Set (ℤ → α)) (hX : X.Nonempty) (hc : IsClosed X)
    (ht : ∀ x ∈ X, ∀ j, translate x j ∈ X) : ∃ x ∈ X, UniformlyRecurrent x := by
  classical
  let S : Set (Set (ℤ → α)) := {Y | Y.Nonempty ∧ IsClosed Y ∧ ∀ x ∈ Y, ∀ j, translate x j ∈ Y}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hsub hch hne
    have := hne.to_subtype
    have hcl : ∀ U ∈ c, IsClosed U := fun U hU => (hsub hU).2.1
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter hcl, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (show IsChain (· ⊇ ·) c from hch.symm).directedOn (fun U hU => (hsub hU).1) (fun U hU => (hcl U hU).isCompact) hcl
    · intro x hx j
      exact mem_sInter.mpr fun U hU => (hsub hU).2.2 x (mem_sInter.mp hx U hU) j
  obtain ⟨Y, hYX, hY, hmin⟩ := zorn_superset_nonempty S hchain X ⟨hX, hc, ht⟩
  obtain ⟨x, hx⟩ := hY.1
  refine ⟨x, hYX hx, ?_⟩
  intro i n
  let U : ℤ → Set (ℤ → α) := fun k => {y | block y k n = block x i n}
  have hopen : ∀ k, IsOpen (U k) := fun k => (clopen_block k n (· = block x i n)).isOpen
  have hcover : Y ⊆ ⋃ k, U k := by
    by_contra! h
    have hne : (Y \ ⋃ k, U k).Nonempty := Set.not_subset.mp h
    have hav : Y \ ⋃ k, U k ∈ S := by
      refine ⟨hne, hY.2.1.sdiff (isOpen_iUnion hopen), ?_⟩
      rintro y ⟨hy, ha⟩ j
      refine ⟨hY.2.2 y hy j, ?_⟩
      intro hj
      obtain ⟨k, hk⟩ := mem_iUnion.mp hj
      change block (translate y j) k n = _ at hk
      rw [block_translate] at hk
      exact ha (mem_iUnion.mpr ⟨j + k, hk⟩)
    exact (hmin hav sdiff_subset hx).2 (mem_iUnion.mpr ⟨i, rfl⟩)
  obtain ⟨F, hF⟩ := hY.2.1.isCompact.elim_finite_subcover U hopen hcover
  obtain ⟨l, hl⟩ := F.finite_toSet.bddBelow
  obtain ⟨r, hr⟩ := F.finite_toSet.bddAbove
  refine ⟨(r - l).toNat, fun j => ?_⟩
  obtain ⟨k, hk, he⟩ := mem_iUnion₂.mp (hF (hY.2.2 x hx (j - l)))
  change block (translate x (j - l)) k n = _ at he
  rw [block_translate] at he
  have hkl : l ≤ k := hl hk
  have hkr : k ≤ r := hr hk
  exact ⟨_, by omega, by omega, he⟩

end Topology

/-- A factorial language with arbitrarily long words supports a uniformly recurrent sequence. -/
theorem recurrent_of_long_words [Finite α] [Nonempty α] (P : List α → Prop)
    (hlong : ∀ n : ℕ, ∃ w : List α, w.length = n ∧ ∀ a b c, w = a ++ b ++ c → P b) :
    ∃ x : ℤ → α, (∀ i n, P (block x i n)) ∧ UniformlyRecurrent x := by
  classical
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  let Q : ℕ → Set (ℤ → α) := fun m =>
    ⋂ (i : ℤ) (n : ℕ) (_ : -(m : ℤ) ≤ i) (_ : i + n ≤ m), {x | P (block x i n)}
  have hclosed (m : ℕ) : IsClosed (Q m) := isClosed_iInter fun i => isClosed_iInter fun n =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => (clopen_block i n P).isClosed
  have hmem (m : ℕ) (x : ℤ → α) : x ∈ Q m ↔
      ∀ (i : ℤ) (n : ℕ), -(m : ℤ) ≤ i → i + n ≤ m → P (block x i n) := by
    simp [Q]
  have hanti : Antitone Q := by
    intro m k hmk x hx
    exact (hmem m x).mpr fun i n hl hr => (hmem k x).mp hx i n (by omega) (by omega)
  have hne (m : ℕ) : (Q m).Nonempty := by
    obtain ⟨w, hw, hp⟩ := hlong (m + m)
    let x : ℤ → α := fun k => w[(k + m).toNat]?.getD (Classical.arbitrary α)
    have he : w = block x (-(m : ℤ)) w.length := by
      conv => lhs; rw [← List.ofFn_get w]
      unfold block
      congr 1
      funext j
      simp [x, j.isLt]
    refine ⟨x, (hmem m x).mpr fun i n hl hr => ?_⟩
    let a := (i + m).toNat
    let c := w.length - (a + n)
    have hl' : w.length = a + n + c := by unfold c a; omega
    have hi : -(m : ℤ) + a = i := by unfold a; omega
    rw [hl', block_add, block_add, hi] at he
    exact hp _ _ _ he
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Q
    (fun a b => ⟨max a b, hanti (le_max_left ..), hanti (le_max_right ..)⟩) hne
    (fun m => (hclosed m).isCompact) hclosed
  let X : Set (ℤ → α) := ⋂ (i : ℤ) (n : ℕ), {x | P (block x i n)}
  have hx (x : ℤ → α) : x ∈ X ↔ ∀ i n, P (block x i n) := by simp [X]
  have hy' : y ∈ X := (hx y).mpr fun i n =>
    (hmem (i.natAbs + n) y).mp (mem_iInter.mp hy _) i n (by omega) (by omega)
  have hc : IsClosed X := isClosed_iInter fun i => isClosed_iInter fun n => (clopen_block i n P).isClosed
  obtain ⟨x, h₁, h₂⟩ := minimal_shift X ⟨y, hy'⟩ hc (fun x h j => (hx _).mpr fun i n => by
    rw [block_translate]
    exact (hx x).mp h _ _)
  exact ⟨x, (hx x).mp h₁, h₂⟩

end StrictStability
