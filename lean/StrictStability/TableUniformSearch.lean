module

public import StrictStability.TableSearch

@[expose] public section

/-! Uniform search for nonextendible output prefixes from finite relation lists. -/

namespace StrictStability.Table

abbrev Description (D : Type) :=
  List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List D

variable {D : Type}

def Description.table (p : Description D) : Table (Fin p.2.2.2.2.length) D where
  root i := i.val ∈ p.1
  next i j := (i.val,j.val) ∈ p.2.1
  left i j := (i.val,j.val) ∈ p.2.2.1
  right i j := (i.val,j.val) ∈ p.2.2.2.1
  output := p.2.2.2.2.get


private theorem range_words (k n : ℕ) (w : List ℕ) :
    w ∈ words (List.range k) n ↔ w.length = n ∧ ∀ i ∈ w, i < k := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih => cases w <;> simp [words, ih, and_assoc, and_left_comm, and_comm]

private theorem enumerate : Primrec₂ fun k n => words (List.range k) n := by
  have step : Primrec₂ fun (k : ℕ) (s : ℕ × List (List ℕ)) =>
      s.2.flatMap fun w => (List.range k).map fun b => b :: w :=
    Primrec.list_flatMap (Primrec.snd.comp .snd) (Primrec.list_map
      (Primrec.list_range.comp (Primrec.fst.comp .fst)) (Primrec.list_cons.comp .snd (Primrec.snd.comp .fst)))
  refine (Primrec.nat_rec (.const [[]]) step).of_eq ?_
  intro k n
  induction n <;> simp [words, *]

private def checks (blank : D) (p : Description D) (w : List D) (n : ℕ) (f : ℕ → ℕ) :=
  f 0 ∈ p.1 ∧ ∀ j < n, (f j, f (j+1)) ∈ p.2.1 ∧ (f j, f (2*j)) ∈ p.2.2.1 ∧
    (f j, f (2*j+1)) ∈ p.2.2.2.1 ∧ (w[j]? = none ∨ w[j]? = some (p.2.2.2.2.getD (f j) blank))

private theorem checks_iff (blank : D) (p : Description D) (w : List D) (n : ℕ)
    (z : ℕ → Fin p.2.2.2.2.length) :
    checks blank p w n (fun i => (z i).val) ↔ p.table.Trial w n z := by
  unfold checks Trial
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  unfold Tests Match Description.table
  simp only [List.getD_eq_getElem _ _ (z j).isLt, List.get_eq_getElem, and_assoc]
  cases w[j]? <;> simp [eq_comm]

private theorem trial_iff (blank : D) (p : Description D) (w : List D) (n : ℕ) :
    (∃ z, p.table.Trial w n z) ↔ ∃ l ∈ words (List.range p.2.2.2.2.length) (2*n+1),
      checks blank p w n (fun i => l.getD i 0) := by
  constructor
  · rintro ⟨z,hz⟩
    let l := List.ofFn fun i : Fin (2*n+1) => (z i).val
    have he (i : ℕ) (hi : i < 2*n+1) : l.getD i 0 = (z i).val := by
      rw [List.getD_eq_getElem _ _ (by simpa only [l, List.length_ofFn] using hi)]
      simp only [l, List.getElem_ofFn]
    refine ⟨l, (range_words _ _ _).mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact (z j).isLt
    rw [← checks_iff blank] at hz
    refine ⟨by simpa only [he 0 (by omega)] using hz.1, fun j hj => ?_⟩
    simpa only [he j (by omega), he (j+1) (by omega), he (2*j) (by omega), he (2*j+1) (by omega)]
      using hz.2 j hj
  · rintro ⟨l,hl,h⟩
    obtain ⟨hlen,hmem⟩ := (range_words _ _ _).mp hl
    have h0 : 0 < p.2.2.2.2.length :=
      Nat.zero_lt_of_lt (hmem _ (List.getElem_mem (by omega : 0 < l.length)))
    have hb (i : ℕ) : l.getD i 0 < p.2.2.2.2.length := by
      by_cases hi : i < l.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact hmem _ (List.getElem_mem hi)
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)] using h0
    exact ⟨fun i => ⟨_,hb i⟩, (checks_iff blank _ _ _ _).mp h⟩

private theorem member {α : Type} [Primcodable α] :
    PrimrecRel fun (a : α) (l : List α) => a ∈ l :=
  (Primrec.eq.exists_mem_list.comp .snd .fst).of_eq fun _ => by simp

variable [Primcodable D]

private theorem primrec_checks (blank : D) :
    PrimrecRel fun (l : List ℕ) (x : (Description D × List D) × ℕ) =>
      checks blank x.1.1 x.1.2 x.2 (fun i => l.getD i 0) := by
  let X := List ℕ × (Description D × List D) × ℕ
  have hp : Primrec fun x : X => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp .snd)
  have hr : PrimrecPred fun x : X => x.1.getD 0 0 ∈ x.2.1.1.1 :=
    member.comp ((Primrec.list_getD 0).comp .fst (.const 0)) (Primrec.fst.comp hp)
  have get {i : ℕ → ℕ} (hi : Primrec i) :
      Primrec fun x : ℕ × X => x.2.1.getD (i x.1) 0 :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp .snd) (hi.comp .fst)
  have hn := Primrec.snd.comp (hp.comp (Primrec.snd (α := ℕ)))
  have hl := Primrec.snd.comp hn
  have ht := Primrec.snd.comp hl
  have hw : Primrec fun x : ℕ × X => x.2.2.1.2[x.1]? :=
    Primrec.list_getElem?.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.snd.comp .snd))) .fst
  have hc : PrimrecRel fun (j : ℕ) (x : X) =>
      (x.1.getD j 0,x.1.getD (j+1) 0) ∈ x.2.1.1.2.1 ∧
      (x.1.getD j 0,x.1.getD (2*j) 0) ∈ x.2.1.1.2.2.1 ∧
      (x.1.getD j 0,x.1.getD (2*j+1) 0) ∈ x.2.1.1.2.2.2.1 ∧
      (x.2.1.2[j]? = none ∨ x.2.1.2[j]? = some (x.2.1.1.2.2.2.2.getD (x.1.getD j 0) blank)) :=
    (member.comp ((get .id).pair (get .succ)) (Primrec.fst.comp hn)).and
      ((member.comp ((get .id).pair (get .nat_double)) (Primrec.fst.comp hl)).and
        ((member.comp ((get .id).pair (get .nat_double_succ)) (Primrec.fst.comp ht)).and
          ((Primrec.eq.comp hw (.const none)).or (Primrec.eq.comp hw
            (Primrec.option_some.comp ((Primrec.list_getD blank).comp
              (Primrec.snd.comp ht) (get .id)))))))
  refine hr.and ?_
  exact (hc.forall_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp .snd)) .id).of_eq
    fun x => by simp

/-- One finite test takes the description, the proposed prefix and the depth as inputs. -/
theorem uniform_trial (blank : D) :
    PrimrecRel fun (x : Description D × List D) (n : ℕ) => ∃ z, x.1.table.Trial x.2 n z := by
  have hk : Primrec fun x : (Description D × List D) × ℕ => x.1.1.2.2.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp .fst)))))
  exact ((primrec_checks blank).exists_mem_list.comp
    (enumerate.comp hk (Primrec.nat_double_succ.comp .snd)) .id).of_eq
    fun x => (trial_iff blank _ _ _).symm

/-- A single semidecision procedure works for all finite descriptions. -/
theorem uniform_forbidden_re (blank : D) :
    REPred fun x : Description D × List D => ¬ x.1.table.Extends x.2 := by
  classical
  refine (Partrec.rfind (uniform_trial blank).not.decide.to_comp.partrec₂).dom_re.of_eq ?_
  intro x
  simp [Nat.rfind_dom, extends_iff]

open Nat.Partrec

/-- Specializing the search yields an index for the forbidden-prefix program. -/
theorem prefix_program (blank : D) :
    ∃ index : Description D → ℕ, Primrec index ∧ ∀ p w,
      ¬ p.table.Extends w ↔ ((Denumerable.ofNat Code (index p)).eval (Encodable.encode w)).Dom := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp (uniform_forbidden_re blank))
  have spec (x : Description D × List D) :
      ¬ x.1.table.Extends x.2 ↔ (c.eval (Encodable.encode x)).Dom := by
    rw [hc]
    simp [Part.dom_iff_mem]
  refine ⟨fun p => Encodable.encode (c.curry (Encodable.encode p)),
    Primrec.encode.comp (Code.primrec₂_curry.comp (.const c) .encode), fun p w => ?_⟩
  rw [Denumerable.ofNat_encode,Code.eval_curry]
  exact spec (p,w)

end StrictStability.Table
