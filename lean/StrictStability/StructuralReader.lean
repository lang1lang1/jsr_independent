module

public import StrictStability.TrackPeriod
public import StrictStability.Periodic

@[expose] public section

/-! Aperiodicity on a reference track forces decay of every repeated edge word. -/

open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

namespace Fold

private def regular (i : ℤ) : Bool :=
  if i = 0 then false else if i % 2 = 0 then regular (i/2) else decide (i%4 = 1)
termination_by i.natAbs
decreasing_by omega

theorem exists_paperfolding : ∃ x, Paperfolding x := by
  refine ⟨regular, paperfolding_of_descent (· = regular) ?_ rfl⟩
  rintro _ rfl
  refine ⟨0, .inl rfl, ?_, ?_⟩
  · intro i
    unfold hit
    rw [regular.eq_1 (0+2*i+1), regular.eq_1 (0+2*i+1+2)]
    split_ifs <;> simp_all <;> omega
  · funext i
    change regular (0+2*i) = regular i
    by_cases hi : i = 0
    · simp [hi]
    rw [regular.eq_1 (0+2*i)]
    simp [hi]

end Fold

variable {α V T ι : Type} {src dst : α → V} {f : T → α → List Bool} {mark : α → Bool}
  {S : ℕ → Prop}

private def extraTrack (f : T → α → List Bool) : Option T → α × Bool → List Bool
  | none, a => [a.2]
  | some t, a => f t a.1

/-- An independent paperfolding track preserves all possible marked outputs. -/
private theorem SymbolicReader.extend (h : SymbolicReader src dst f mark S) :
    SymbolicReader (src ∘ Prod.fst) (dst ∘ Prod.fst) (extraTrack f) (mark ∘ Prod.fst) S := by
  obtain ⟨y, hy⟩ := Fold.exists_paperfolding
  have lift (x : ℤ → α) (hx : Admissible src dst f x) :
      Admissible (src ∘ Prod.fst) (dst ∘ Prod.fst) (extraTrack f) (fun i => (x i, y i)) := by
    refine ⟨hx.1, ?_⟩
    rintro (_ | j)
    · exact ⟨y, ⟨id, fun i => by simp [extraTrack, block, List.ofFn_succ]⟩, hy⟩
    · exact hx.2 j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | j) a
    · exact Nat.zero_lt_one
    · exact h.nonempty j a.1
  · intro x hx
    exact h.sound (Prod.fst ∘ x) ⟨hx.1, fun j => hx.2 (some j)⟩
  · obtain ⟨x,hx,he⟩ := h.blank
    exact ⟨_, lift x hx, he⟩
  · intro n hn hs
    obtain ⟨x,a,hx,he⟩ := h.realize n hn hs
    exact ⟨_, a, lift x hx, he⟩

variable [Fintype α] [Fintype V] [Nonempty V] [DecidableEq V] [Fintype T]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : Bool → Matrix ι ι ℝ}

private theorem SymbolicReader.tracked [Nonempty T] (h : SymbolicReader src dst f mark S)
    (hp : Recognizes F Fold.Paperfolding) :
    ∃ (k d : ℕ) (_ : NeZero k) (_ : NeZero d) (A : Fin k → Square d ℝ) (m : Fin k → Bool),
      (∀ a, RationalEntries (A a)) ∧ (∀ a i j, 0 ≤ A a i j) ∧
      (∃ C, 0 < C ∧ ProductBound A C) ∧ AllDecay A ∧ Reads A m S := by
  obtain ⟨z, hz, hz'⟩ := h.blank
  have : Nonempty α := ⟨z 0⟩
  obtain ⟨d, hd, D, hD⟩ := admissible_matrices src dst hp f h.nonempty
  obtain ⟨C, hc, hb⟩ := hD.bounded
  have ha := allDecay_of_no_periodic D hc hb fun x hr hx =>
    (hD.sound x hr hx).aperiodic h.nonempty
  let e := Fintype.equivFin α
  refine ⟨Fintype.card α, d, ⟨Fintype.card_pos.ne'⟩, hd, D ∘ e.symm, mark ∘ e.symm,
    fun a => hD.rational _, fun a => hD.nonneg _,
    ⟨C, hc, fun w => by rw [word_map]; exact hb _⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [word_map]
    exact ha _ (by simpa using hw)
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

theorem SymbolicReader.decaying_matrices (h : SymbolicReader src dst f mark S)
    (hp : Recognizes F Fold.Paperfolding) :
    ∃ (k d : ℕ) (_ : NeZero k) (_ : NeZero d) (A : Fin k → Square d ℝ) (m : Fin k → Bool),
      (∀ a, RationalEntries (A a)) ∧ (∀ a i j, 0 ≤ A a i j) ∧
      (∃ C, 0 < C ∧ ProductBound A C) ∧ AllDecay A ∧ Reads A m S := by
  rcases isEmpty_or_nonempty T with _ | _
  · exact h.extend.tracked hp
  · exact h.tracked hp

end StrictStability

