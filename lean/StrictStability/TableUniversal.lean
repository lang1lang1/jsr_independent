module

public import StrictStability.TableAlphabet

@[expose] public section

namespace StrictStability.Table
open Nat.Partrec

variable {D : Type} [Primcodable D]

private def BadPair (w : List (Bool × D)) : Prop :=
  ∃ e ∈ List.range w.length,
    ((w.map Prod.fst)[e]? = some true ∧ (e = 0 ∨ (w.map Prod.fst)[e-1]? = some false)) ∧
    Rejects (Denumerable.ofNat Code e) (w.map Prod.snd)

private theorem badPair_prim : PrimrecPred (BadPair (D := D)) := by
  have hf : Primrec fun w : List (Bool × D) => w.map Prod.fst := Primrec.list_map .id (Primrec.fst.comp .snd)
  have hg : Primrec fun w : List (Bool × D) => w.map Prod.snd := Primrec.list_map .id (Primrec.snd.comp .snd)
  have hr : PrimrecRel fun e (w : List (Bool × D)) =>
      (w.map Prod.fst)[e]? = some true ∧ (e = 0 ∨ (w.map Prod.fst)[e-1]? = some false) :=
    (Primrec.eq.comp (Primrec.list_getElem?.comp (hf.comp .snd) .fst) (.const _)).and
      ((Primrec.eq.comp .fst (.const 0)).or (Primrec.eq.comp
        (Primrec.list_getElem?.comp (hf.comp .snd) (Primrec.nat_sub.comp .fst (.const 1))) (.const _)))
  have ht : PrimrecRel fun n (p : ℕ × List D) =>
      (Code.evaln p.2.length (Denumerable.ofNat Code p.1) (Encodable.encode (p.2.take n))).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (((Primrec.list_length.comp (Primrec.snd.comp .snd)).pair
        ((Primrec.ofNat Code).comp (Primrec.fst.comp .snd))).pair
        (Primrec.encode.comp (Primrec.list_take.comp .fst (Primrec.snd.comp .snd)))))) (.const true)
  have hu : PrimrecRel fun e (w : List (Bool × D)) => Rejects (Denumerable.ofNat Code e) (w.map Prod.snd) :=
    ht.exists_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.list_length.comp (hg.comp .snd)))) (Primrec.fst.pair (hg.comp .snd))
  have hand : PrimrecRel fun e (w : List (Bool × D)) =>
      ((w.map Prod.fst)[e]? = some true ∧ (e = 0 ∨ (w.map Prod.fst)[e-1]? = some false)) ∧
      Rejects (Denumerable.ofNat Code e) (w.map Prod.snd) := hr.and hu
  exact hand.exists_mem_list.comp (Primrec.list_range.comp .list_length) .id

private def pairedPrefix (e : ℕ) (a : ℕ → D) (l : ℕ) :=
  List.ofFn fun i : Fin l => (decide (e ≤ i.val),a i)

omit [Primcodable D] in
private theorem first_rise (e : ℕ) (a : ℕ → D) (l k : ℕ) (hk : k < l) :
    ((pairedPrefix e a l).map Prod.fst)[k]? = some true ∧
      (k = 0 ∨ ((pairedPrefix e a l).map Prod.fst)[k-1]? = some false) ↔ k = e := by
  have hi : k-1 < l := by omega
  simp [pairedPrefix,hk,hi]
  omega

omit [Primcodable D] in
private theorem second_take (e : ℕ) (a : ℕ → D) {n l : ℕ} (hn : n ≤ l) :
    ((pairedPrefix e a l).map Prod.snd).take n = List.ofFn fun i : Fin n => a i := by
  apply List.ext_getElem
  · simp [pairedPrefix,hn]
  · intros; simp [pairedPrefix]

/-- A single finite table reads a program number from the cut in its first
track and forbids every prefix accepted by that program on the second. -/
theorem universal_prefix [Finite D] (blank : D) :
    ∃ (B : Type) (_ : Finite B) (T : Table B (Bool × D)), ∀ (e : ℕ) (a : ℕ → D),
      T.Produces (fun j => (decide (e ≤ j), a j)) ↔
        ∀ n, ¬ ((Denumerable.ofNat Code e).eval (Encodable.encode (List.ofFn fun i : Fin n => a i))).Dom := by
  obtain ⟨B,hB,T,hT⟩ := Tape.realize (false,blank) badPair_prim.computablePred.to_re
  refine ⟨B,hB,T,fun e a => (hT _).trans ?_⟩
  change (∀ l, ¬ BadPair (pairedPrefix e a l)) ↔ _
  have len (l : ℕ) : (pairedPrefix e a l).length = l := List.length_ofFn
  simp only [BadPair,Rejects,List.length_map,len,List.mem_range,Nat.lt_succ_iff]
  constructor
  · intro hs n hdom
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp hx
    let l := e+1+n+t
    have he : e < l := by unfold l; omega
    have hn : n ≤ l := by unfold l; omega
    refine hs l ⟨e,he,(first_rise e a l e he).mpr rfl,n,hn,?_⟩
    rw [second_take e a hn]
    exact Option.isSome_iff_exists.mpr ⟨x,Code.evaln_mono (by unfold l; omega) ht⟩
  · rintro hs l ⟨k,hk,hr,n,hn,ht⟩
    obtain rfl := (first_rise e a l k hk).mp hr
    rw [second_take _ a hn] at ht
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ht
    exact hs n (Part.dom_iff_mem.mpr ⟨x,Code.evaln_sound hx⟩)

end StrictStability.Table
