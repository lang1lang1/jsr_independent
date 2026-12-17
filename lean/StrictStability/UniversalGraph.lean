module

public import StrictStability.RestrictedReader
public import StrictStability.TableAlphabet
public import StrictStability.Assembly

@[expose] public section

/-! A fixed bounded family of rational matrices reading a two-bit closed language. -/

namespace StrictStability.Universal
open Reader

/-- A single graph and a single matrix family work for all outputs of the language. -/
theorem graph {L : (ℕ → Bool × Bool) → Prop}
    (h : ∃ bad : List (Bool × Bool) → Prop, REPred bad ∧ ∀ a, L a ↔ ∀ l,
      ¬ bad (List.ofFn fun i : Fin l => a i)) (hne : ∃ a, L a) :
    ∃ (k d : ℕ) (_ : NeZero k) (_ : NeZero d) (D : Fin k → Square d ℝ) (out : Fin k → Bool × Bool),
      (∀ i, RationalEntries (D i)) ∧ (∀ i j l, 0 ≤ D i j l) ∧
      (∃ C, 0 < C ∧ ProductBound D C) ∧
      (∀ x, UniformlyRecurrent x → Extremal D x → ∀ p : ℕ, 0 < p → ¬ Function.Periodic x (p:ℤ)) ∧
      (∀ x, UniformlyRecurrent x → Extremal D x → ∃ a c, L a ∧ Compatible c ∧
        ∀ i j, layerAt c i = some j → out (x i) = a j) ∧
      (∀ a, L a → ∃ x, Extremal D x ∧ ∀ i j, layerAt third i = some j → out (x i) = a j) := by
  classical
  obtain ⟨bad,hbad,hL⟩ := h
  obtain ⟨B,hB,T,ht⟩ := Table.Tape.realize (false,false) hbad
  let _ := Fintype.ofFinite B
  let C : Set (Phase × B) := Set.univ
  let m := Fintype.card C
  obtain ⟨read,hs,hr⟩ := restricted_graph (d := m) T C Nat.lt_two_pow_self.le
  let E := Edge T read
  have lift (a : ℕ → Bool × Bool) (ha : L a) : ∃ x : ℤ → E, Tracks T read x ∧
      ∀ i j, layerAt third i = some j → output T read (x i) = a j := by
    obtain ⟨z,hz,ho⟩ := (ht a).mpr ((hL a).mp ha)
    obtain ⟨x,hx,he⟩ := hr z ⟨hz,fun _ => Set.mem_univ _⟩
    exact ⟨x,hx,fun i j hij => (he i j hij).trans (ho j)⟩
  obtain ⟨a,ha⟩ := hne
  obtain ⟨x,_,_⟩ := lift a ha
  let _ : Nonempty E := ⟨x 0⟩
  let src' : E → Vertex := fun e => src e.val
  let dst' : E → Vertex := fun e => dst e.val
  let emit' : Option (Track m) → E → List Bool := fun j e => emit j e.val
  have hpos (j : Option (Track m)) (e : E) : 0 < (emit' j e).length := emit_pos j e.val
  obtain ⟨F,hF⟩ := Fold.folding_representation
  obtain ⟨d,hd,D,hD⟩ := admissible_matrices src' dst' hF emit' hpos
  obtain ⟨b,hb,hbound⟩ := hD.bounded
  let e := Fintype.equivFin E
  refine ⟨Fintype.card E,d,⟨Fintype.card_pos.ne'⟩,hd,D ∘ e.symm,output T read ∘ e.symm,
    fun i => hD.rational _,fun i => hD.nonneg _,⟨b,hb,fun w => by rw [word_map]; exact hbound _⟩,?_,?_,?_⟩
  · intro y hy he p hp hper
    have hh := hD.sound _ (hy.map e.symm) ((extremal_map _ _ _).mp he)
    exact hh.aperiodic hpos p hp (fun i => congrArg e.symm (hper i))
  · intro y hy he
    have hh := hD.sound _ (hy.map e.symm) ((extremal_map _ _ _).mp he)
    obtain ⟨z,c,hz,hc,ho⟩ := hs (e.symm ∘ y) hh
    exact ⟨T.output ∘ z,c,(hL _).mpr ((ht _).mp ⟨z,hz.1,fun _ => rfl⟩),hc,ho⟩
  · intro v hv
    obtain ⟨y,hy,ho⟩ := lift v hv
    refine ⟨e ∘ y,(extremal_map _ _ _).mpr ?_,?_⟩
    · simpa [Function.comp_def] using hD.complete y hy
    · simpa [Function.comp_def] using ho

end StrictStability.Universal
