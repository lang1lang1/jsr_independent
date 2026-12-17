module

public import StrictStability.UniversalGraph
public import StrictStability.UniversalMarks
public import StrictStability.Selector

@[expose] public section

/-! A fixed graph with a clock selecting the code of the complement recognizer. -/
noncomputable section
namespace StrictStability.Universal
open Reader

private theorem lift {k d : ℕ} [NeZero k] [NeZero d] {D : Fin k → Square d ℝ}
    {out : Fin k → Bool × Bool} {e : ℕ}
    (he : ∀ x, Extremal (Marked.returns D (Prod.fst ∘ out) (select e)) x ↔
      Extremal D x ∧ Extremal (fun bit => Clock.edge bit (select e)) ((Prod.fst ∘ out) ∘ x))
    (hc : ∀ a, Language a → ∃ x, Extremal D x ∧ ∀ i j, layerAt third i = some j → out (x i) = a j)
    {a : ℕ → Bool × Bool} (ha : Language a) (h : ∀ j, (a j).1 = true ↔ e+1 ≤ j) :
    ∃ x, Extremal (Marked.returns D (Prod.fst ∘ out) (select e)) x ∧
      ∀ i j, layerAt third i = some j → (out (x i)).2 = (a j).2 := by
  obtain ⟨x,hx,ho⟩ := hc a ha
  refine ⟨x, (he x).mpr ⟨hx,?_⟩, fun i j hj => congrArg Prod.snd (ho i j hj)⟩
  obtain ⟨ht,hu⟩ := select_range e
  apply Clock.spacing_extremal ht.le hu (a := third (e+1)) (by positivity) (select_eq e)
  intro i
  obtain ⟨j,hj⟩ := third_regular i
  simpa only [Function.comp_apply,ho i j hj,Nat.cast_pow,Nat.cast_ofNat] using
    (h j).trans (third_compatible.layer_iff hj (e+1))

theorem universal_reader : ∃ (k d : ℕ) (_ : NeZero k) (_ : NeZero d) (D : Fin k → Square d ℝ)
    (m b : Fin k → Bool), (∀ i, RationalEntries (D i)) ∧ ∀ e : ℕ,
    let A := Marked.returns D m (select e)
    (∀ i j l, 0 ≤ A i j l) ∧ (∃ C, 0 < C ∧ ProductBound A C) ∧ AllDecay A ∧ Reads A b (Accept e) := by
  obtain ⟨a,ha,_⟩ := blank 0
  obtain ⟨k,d,hk,hd,D,out,hq,hn,⟨C,hC,hb⟩,haper,hs,hc⟩ := graph effectively_closed ⟨a,ha⟩
  let m := Prod.fst ∘ out
  let b := Prod.snd ∘ out
  refine ⟨k,d,hk,hd,D,m,b,hq,fun e => ?_⟩
  obtain ⟨ht,hu⟩ := select_range e
  obtain ⟨hp,⟨K,hK,hB⟩,he⟩ := selector D m hn hC hb ht.le hu
  refine ⟨hp,⟨K,hK,hB⟩,allDecay_of_no_periodic _ hK hB (fun x hr hx =>
    haper x hr ((he x).mp hx).1),?_,?_,?_⟩
  · intro x hr hx
    obtain ⟨hD,hM⟩ := (he x).mp hx
    obtain ⟨v,c,hv,hc',ho⟩ := hs x hr hD
    exact sound hv hc' (fun i j hj => ho i j hj) (hr.map m) hM
  · obtain ⟨v,hv,hm,hv'⟩ := blank e
    obtain ⟨x,hx,ho⟩ := lift he hc hv hm
    refine ⟨x,hx,funext fun i => ?_⟩
    obtain ⟨j,hj⟩ := third_regular i
    exact (ho _ _ hj).trans (hv' j)
  · intro n hn' hne
    obtain ⟨v,hv,hm,hv'⟩ := realize hn' hne
    obtain ⟨x,hx,ho⟩ := lift he hc hv hm
    refine ⟨x,third n,hx,fun i => ?_⟩
    obtain ⟨j,hj⟩ := third_regular i
    simpa only [b,Function.comp_apply,ho _ _ hj,Nat.cast_pow,Nat.cast_ofNat] using
      (hv' j).trans (third_compatible.layer_iff hj n)

end StrictStability.Universal
