module

public import StrictStability.TableSearch

@[expose] public section

namespace StrictStability.Table

/-- The all-zero sequence and the positive cuts prescribed by `S`. -/
def Threshold (S : ℕ → Prop) (a : ℕ → Bool) : Prop :=
  (∀ j, a j = false) ∨ ∃ n, 0 < n ∧ S n ∧ ∀ j, a j = true ↔ n ≤ j

def ForbiddenCut (S : ℕ → Prop) (w : List Bool) : Prop :=
  (w[0]? = some true ∨ w[w.length-2]? = some true ∧ w[w.length-1]? = some false) ∨
  ((w[w.length-2]? = some false ∧ w[w.length-1]? = some true) ∧ ¬ S (w.length-1))

theorem forbiddenCut_re (S : ℕ → Prop) (hS : REPred fun j => ¬ S j) : REPred (ForbiddenCut S) := by
  let dec (w : List Bool) := w[0]? = some true ∨
    w[w.length-2]? = some true ∧ w[w.length-1]? = some false
  let rise (w : List Bool) := w[w.length-2]? = some false ∧ w[w.length-1]? = some true
  have sub (n : ℕ) : Primrec fun w : List Bool => w.length - n :=
    Primrec.nat_sub.comp .list_length (.const n)
  have last (n : ℕ) (b : Bool) : PrimrecPred fun w : List Bool => w[w.length-n]? = some b :=
    Primrec.eq.comp (Primrec.list_getElem?.comp .id (sub n)) (.const _)
  have hd : PrimrecPred dec := (Primrec.eq.comp (Primrec.list_getElem?.comp .id (.const 0))
    (.const (some true))).or ((last 2 true).and (last 1 false))
  have hr : PrimrecPred rise := (last 2 false).and (last 1 true)
  classical
  have h : Partrec (fun w : List Bool => cond (decide (rise w))
      (Part.assert (¬ S (w.length-1)) fun _ => Part.some ()) Part.none) :=
    Partrec.cond hr.decide.to_comp (Partrec.comp hS (sub 1).to_comp) Partrec.none
  obtain ⟨f, hf, he⟩ := Partrec.merge' hd.computablePred.to_re h
  refine hf.dom_re.of_eq fun w => ?_
  rw [(he w).2]
  change _ ↔ dec w ∨ rise w ∧ ¬ S (w.length-1)
  by_cases hw : rise w <;> simp [hw, Part.dom_iff_mem]

private theorem threshold_local (S : ℕ → Prop) (a : ℕ → Bool) :
    Threshold S a ↔ a 0 = false ∧
      ∀ i, (a i = true → a (i+1) = true) ∧ (a i = false → a (i+1) = true → S (i+1)) := by
  constructor
  · rintro (h | ⟨n, hn, hs, ha⟩)
    · simp [h]
    refine ⟨by simpa [hn.ne'] using mt (ha 0).mp (Nat.not_le.mpr hn), fun i => ⟨?_, ?_⟩⟩
    · exact fun hi => (ha _).mpr (Nat.le_succ_of_le ((ha i).mp hi))
    · intro hi hj
      have := (ha _).mp hj
      have hni : ¬ n ≤ i := fun h => by simpa [hi] using (ha i).mpr h
      rwa [show i+1 = n by omega]
  rintro ⟨h0, h⟩
  by_cases ht : ∃ i, a i = true
  · let n := Nat.find ht
    have hn : a n = true := Nat.find_spec ht
    have hpos : 0 < n := Nat.pos_of_ne_zero (fun he => by simp [he, h0] at hn)
    have hprev : a (n-1) = false := Bool.eq_false_iff.mpr (Nat.find_min ht (show n-1 < n by omega))
    have hs := (h (n-1)).2 hprev
    rw [Nat.sub_add_cancel hpos] at hs
    refine Or.inr ⟨n, hpos, hs hn, fun j => ⟨fun hj => Nat.find_min' ht hj, ?_⟩⟩
    intro hj
    induction j, hj using Nat.le_induction with
    | base => exact hn
    | succ j _ ih => exact (h j).1 ih
  exact Or.inl fun i => Bool.eq_false_iff.mpr fun hi => ht ⟨i, hi⟩

private theorem cut_succ (S : ℕ → Prop) (a : ℕ → Bool) (i : ℕ) :
    ¬ ForbiddenCut S (List.ofFn fun j : Fin (i+2) => a j) ↔ a 0 = false ∧
      (a i = true → a (i+1) = true) ∧ (a i = false → a (i+1) = true → S (i+1)) := by
  simp only [ForbiddenCut, List.length_ofFn, Nat.add_sub_cancel,
    show i+2-1 = i+1 by omega, List.getElem?_ofFn]
  cases a 0 <;> cases a i <;> cases a (i+1) <;> simp

theorem threshold_effectively_closed (S : ℕ → Prop) (hS : REPred fun j => ¬ S j) :
    REPred (ForbiddenCut S) ∧ ∀ a, Threshold S a ↔
      ∀ n, ¬ ForbiddenCut S (List.ofFn fun i : Fin n => a i) := by
  refine ⟨forbiddenCut_re S hS, fun a => ?_⟩
  rw [threshold_local]
  constructor
  · rintro ⟨h0, h⟩ (_|_|i)
    · simp [ForbiddenCut]
    · simp [ForbiddenCut, h0]
    · exact (cut_succ S a i).mpr ⟨h0, h i⟩
  intro h
  exact ⟨((cut_succ S a 0).mp (h 2)).1, fun i => ((cut_succ S a i).mp (h (i+2))).2⟩

end StrictStability.Table

