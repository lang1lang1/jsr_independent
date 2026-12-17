module

public import StrictStability.TableFill

@[expose] public section

namespace StrictStability.Table.Tape

variable {D : Type} [Primcodable D]

/-- Finite local implementations of primitive recursive predicates on nonempty input words. -/
def Compiler (D : Type) [Primcodable D] : Prop :=
  ∀ reject : List D → Prop, PrimrecPred reject →
    ∃ (C : Type) (_ : Finite C) (M : Rule D C), Checks M reject ∧ Accepts M reject

/-- Equivalence between the finite local constraints and the prescribed closed set. -/
theorem realize_of_compiler [Finite D] (hc : Compiler D) (blank : D) {bad : List D → Prop} (hb : REPred bad) :
    ∃ (B : Type) (_ : Finite B) (T : Table B D),
      ∀ a, T.Produces a ↔ ∀ l, ¬ bad (List.ofFn fun i : Fin l => a i) := by
  obtain ⟨reject, hr, he⟩ := compile_reloads blank hb
  obtain ⟨C, hC, M, hm, ha⟩ := hc reject hr
  refine ⟨Site D C, inferInstance, table M, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨z,hz,hout⟩
    have hh := history hz
    change ∀ j, (z j).out = a j at hout
    rw [funext hout] at hh
    obtain ⟨hu, hp⟩ := passes hm hz
    exact (he a _ hh (fun r => (z (2^r)).load = true) hu).mp hp
  · intro hbad
    obtain ⟨h, hh⟩ := exists_history a
    exact fill hh ha fun n => (he a h hh (fun _ => True)
      (fun i => ⟨i, trivial, Nat.lt_two_pow_self.le⟩)).mpr hbad n trivial

theorem threshold (hc : Compiler Bool) {S : ℕ → Prop} (hs : REPred fun n => ¬ S n) :
    ∃ (B : Type) (_ : Finite B) (T : Table B Bool), ∀ a, T.Produces a ↔ Threshold S a := by
  obtain ⟨hre,he⟩ := threshold_effectively_closed S hs
  obtain ⟨B,hB,T,ht⟩ := realize_of_compiler hc false hre
  exact ⟨B,hB,T,fun a => (ht a).trans (he a).symm⟩

end StrictStability.Table.Tape
