module

public import StrictStability.TableThreshold
public import Mathlib.Computability.PartrecCode

@[expose] public section

/-! An effectively closed two-track language for the universal nonhalting relation. -/

namespace StrictStability.Universal
open Nat.Partrec (Code)
open Denumerable (ofNat)

def Accept (e n : ℕ) : Prop := ¬ ((ofNat Code e).eval n).Dom

def Language (a : ℕ → Bool × Bool) :=
  Table.Threshold (fun _ => True) (Prod.fst ∘ a) ∧
  Table.Threshold (fun _ => True) (Prod.snd ∘ a) ∧
  ∀ e n : ℕ, (∀ j, (a j).1 = true ↔ e+1 ≤ j) → 0 < n →
    (∀ j, (a j).2 = true ↔ n ≤ j) → Accept e n

private abbrev Word := List (Bool × Bool)
private abbrev Test := ℕ × ℕ × ℕ
private abbrev cut := Table.ForbiddenCut (fun _ => True)

private def rise (w : List Bool) (i : ℕ) := w[i]? = some false ∧ w[i+1]? = some true

private def rejects (w : Word) (p : Test) :=
  cut (w.map Prod.fst) ∨ cut (w.map Prod.snd) ∨
  (rise (w.map Prod.fst) p.1 ∧ rise (w.map Prod.snd) p.2.1 ∧
    (Code.evaln p.2.2 (ofNat Code p.1) (p.2.1+1)).isSome = true)

private theorem prim_cut : PrimrecPred cut := by
  have last (n : ℕ) (b : Bool) : PrimrecPred fun w : List Bool => w[w.length-n]? = some b :=
    Primrec.eq.comp (Primrec.list_getElem?.comp .id (Primrec.nat_sub.comp .list_length (.const n))) (.const _)
  have head : PrimrecPred fun w : List Bool => w[0]? = some true :=
    Primrec.eq.comp (Primrec.list_getElem?.comp .id (.const 0)) (.const _)
  exact (head.or ((last 2 true).and (last 1 false))).of_eq fun w => by simp [cut, Table.ForbiddenCut]

private theorem prim_rise : PrimrecRel rise :=
  (Primrec.eq.comp (Primrec.list_getElem?.comp .fst .snd) (.const (some false))).and
    (Primrec.eq.comp (Primrec.list_getElem?.comp .fst (Primrec.succ.comp .snd)) (.const (some true)))

private theorem prim_rejects : PrimrecRel rejects := by
  have hleft : Primrec fun p : Word × Test => p.1.map Prod.fst :=
    Primrec.list_map .fst (Primrec.fst.comp .snd)
  have hright : Primrec fun p : Word × Test => p.1.map Prod.snd :=
    Primrec.list_map .fst (Primrec.snd.comp .snd)
  have e : Primrec fun p : Word × Test => p.2.1 := Primrec.fst.comp .snd
  have m : Primrec fun p : Word × Test => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have t : Primrec fun p : Word × Test => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  have ev := Code.primrec_evaln.comp ((t.pair ((Primrec.ofNat Code).comp e)).pair (Primrec.succ.comp m))
  exact (prim_cut.comp hleft).or ((prim_cut.comp hright).or ((prim_rise.comp hleft e).and
    ((prim_rise.comp hright m).and (Primrec.eq.comp (Primrec.option_isSome.comp ev) (.const true)))))

private theorem re_bad : REPred fun w => ∃ p, rejects w p := by
  classical
  have h : PrimrecRel fun (w : Word) (n : ℕ) => rejects w (ofNat Test n) :=
    prim_rejects.comp .fst ((Primrec.ofNat Test).comp .snd)
  refine (Partrec.rfind h.decide.to_comp.partrec₂).dom_re.of_eq fun w => ?_
  suffices (∃ n, rejects w (ofNat Test n)) ↔ ∃ p, rejects w p by
    simpa [Nat.rfind_dom] using this

  exact ⟨fun ⟨n,hn⟩ => ⟨_,hn⟩, fun ⟨p,hp⟩ => ⟨Encodable.encode p, by rwa [Denumerable.ofNat_encode]⟩⟩

private theorem cut_iff (a : ℕ → Bool) : Table.Threshold (fun _ => True) a ↔
    ∀ l, ¬ cut (List.ofFn fun i : Fin l => a i) := by
  have hp : REPred fun _ : ℕ => ¬ True :=
    (show ComputablePred (fun _ : ℕ => ¬ True) from ⟨inferInstance, Computable.const false⟩).to_re
  exact (Table.threshold_effectively_closed (fun _ => True) hp).2 a

private theorem rise_iff (a : ℕ → Bool) (l i : ℕ) :
    rise (List.ofFn fun j : Fin l => a j) i ↔ i+1 < l ∧ a i = false ∧ a (i+1) = true := by
  simp only [rise, List.getElem?_ofFn]
  split_ifs <;> simp_all; omega

private theorem identifies {a : ℕ → Bool} (h : Table.Threshold (fun _ => True) a)
    {l i : ℕ} (hr : rise (List.ofFn fun j : Fin l => a j) i) :
    ∀ j, a j = true ↔ i+1 ≤ j := by
  obtain ⟨_,h0,h1⟩ := (rise_iff a l i).mp hr
  rcases h with h | ⟨n,_,_,hn⟩
  · simp [h] at h1
  have hu := (hn _).mp h1
  have hl : ¬ n ≤ i := fun hi => by simpa [h0] using (hn i).mpr hi
  rwa [show i+1 = n by omega]

private theorem sees {a : ℕ → Bool} {i l : ℕ} (ha : ∀ j, a j = true ↔ i+1 ≤ j) (hl : i+1 < l) :
    rise (List.ofFn fun j : Fin l => a j) i := by
  exact (rise_iff a l i).mpr ⟨hl, Bool.eq_false_iff.mpr (mt (ha i).mp (by omega)), (ha _).mpr le_rfl⟩

theorem effectively_closed : ∃ bad : List (Bool × Bool) → Prop, REPred bad ∧
    ∀ a, Language a ↔ ∀ l, ¬ bad (List.ofFn fun i : Fin l => a i) := by
  refine ⟨_, re_bad, fun a => ?_⟩
  simp only [rejects, List.map_ofFn, Function.comp_def]
  constructor
  · rintro ⟨h₁,h₂,h⟩ l ⟨⟨e,m,t⟩,hl | hr | ⟨he,hm,ht⟩⟩
    · exact (cut_iff _).mp h₁ l hl
    · exact (cut_iff _).mp h₂ l hr
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht
    exact h e (m+1) (identifies h₁ he) (Nat.succ_pos m) (identifies h₂ hm)
      (Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound (k := t) hv⟩)
  intro h
  refine ⟨(cut_iff _).mpr (fun l hl => h l ⟨(0,0,0), Or.inl hl⟩),
    (cut_iff _).mpr (fun l hr => h l ⟨(0,0,0), Or.inr (Or.inl hr)⟩), ?_⟩
  rintro e (_ | m) he hn hm hd
  · omega
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp hv
  exact h (e+m+2) ⟨(e,m,t), Or.inr (Or.inr ⟨sees (a := Prod.fst ∘ a) (i := e) he (by omega),
    sees (a := Prod.snd ∘ a) (i := m) hm (by omega), Option.isSome_iff_exists.mpr ⟨v,ht⟩⟩)⟩

end StrictStability.Universal
