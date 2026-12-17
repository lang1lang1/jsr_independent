module

public import StrictStability.Table
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.GetD

@[expose] public section

namespace StrictStability.Table

variable {B D : Type}

/-- All assignments of a prescribed length, in alphabet order. -/
def words (alphabet : List B) : ℕ → List (List B)
  | 0 => [[]]
  | n+1 => (words alphabet n).flatMap fun w => alphabet.map fun b => b :: w

theorem mem_words (alphabet : List B) (ha : ∀ b, b ∈ alphabet) (n : ℕ) (w : List B) :
    w ∈ words alphabet n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w <;> simp [words, ih, ha]

variable [Primcodable B] [Primcodable D]

theorem primrec_words (alphabet : List B) : Primrec (words alphabet) := by
  have step : Primrec₂ fun (_ : ℕ) (L : List (List B)) =>
      L.flatMap fun w => alphabet.map fun b => b :: w :=
    Primrec.list_flatMap .snd (Primrec.list_map (.const alphabet)
      (Primrec.list_cons.comp .snd (Primrec.snd.comp .fst)))
  exact (Primrec.nat_rec₁ [[]] step).of_eq fun n => by
    induction n <;> simp [words, *]

private theorem finite_test {α : Type} [Primcodable α] [Finite α] (f : α → Prop) :
    PrimrecPred f := by
  classical
  exact (Primrec.dom_finite (fun b => decide (f b))).primrecPred

variable [Finite B] [Finite D] (T : Table B D)

private theorem primrec_trial (b : B) : PrimrecRel fun (l : List B) (p : List D × ℕ) =>
    T.Trial p.1 p.2 (fun i => l.getD i b) := by
  have hroot : PrimrecPred fun x : List B × List D × ℕ => T.root (x.1.getD 0 b) :=
    (finite_test T.root).comp ((Primrec.list_getD b).comp .fst (.const 0))
  have hi : PrimrecRel fun (j : ℕ) (x : List B × List D × ℕ) =>
      T.Tests (fun i => x.1.getD i b) j ∧ T.Match x.2.1 (fun i => x.1.getD i b) j := by
    let test : (B × B × B × B × Option D) → Prop := fun p =>
      (T.next p.1 p.2.1 ∧ T.left p.1 p.2.2.1 ∧ T.right p.1 p.2.2.2.1) ∧
        ∀ d ∈ p.2.2.2.2, T.output p.1 = d
    have get {i : ℕ → ℕ} (hi : Primrec i) :
        Primrec fun x : ℕ × List B × List D × ℕ => x.2.1.getD (i x.1) b :=
      (Primrec.list_getD b).comp (Primrec.fst.comp .snd) (hi.comp .fst)
    exact (finite_test test).comp ((get .id).pair ((get .succ).pair ((get .nat_double).pair
      ((get .nat_double_succ).pair (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst)))))
  refine hroot.and ?_
  exact (hi.forall_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp .snd)) .id).of_eq
    fun x => by simp

theorem primrec_exists_trial : PrimrecRel fun (w : List D) (n : ℕ) => ∃ z, T.Trial w n z := by
  classical
  cases isEmpty_or_nonempty B with
  | inl he =>
    exact (finite_test (fun _ : Bool => False) |>.comp (Primrec.const true)).of_eq fun x =>
      ⟨False.elim, fun ⟨z, _⟩ => isEmptyElim (z 0)⟩
  | inr hb =>
    obtain ⟨b⟩ := hb
    let := Fintype.ofFinite B
    let alphabet : List B := Finset.univ.toList
    have ha (u : B) : u ∈ alphabet := by simp [alphabet]
    refine ((T.primrec_trial b).exists_mem_list.comp
      ((primrec_words alphabet).comp (Primrec.nat_double_succ.comp .snd)) .id).of_eq ?_
    rintro ⟨w, n⟩
    constructor
    · rintro ⟨l, _, hl⟩
      exact ⟨_, hl⟩
    rintro ⟨z, hr, hz⟩
    let l := List.ofFn fun i : Fin (2*n+1) => z i
    have he (i : ℕ) (hi : i < 2*n+1) : l.getD i b = z i := by
      rw [List.getD_eq_getElem _ _ (by simpa only [l, List.length_ofFn] using hi)]
      simp only [l, List.getElem_ofFn]
    refine ⟨l, (mem_words alphabet ha _ _).mpr (by simp [l]), ?_⟩
    change T.Trial w n (fun i => l.getD i b)
    refine ⟨by simpa only [he 0 (by omega)] using hr, fun j hj => ?_⟩
    simpa only [Tests, Match, he j (by omega), he (j+1) (by omega), he (2*j) (by omega),
      he (2*j+1) (by omega)] using hz j hj

/-- The nonextendible prefixes form a recursively enumerable language. -/
theorem forbidden_re : REPred fun w => ¬ T.Extends w := by
  classical
  have hf := (T.primrec_exists_trial.not.decide.to_comp.partrec₂)
  refine (Partrec.rfind hf).dom_re.of_eq ?_
  intro w
  simp [Nat.rfind_dom, T.extends_iff]

/-- Every finite table presents an effectively closed output set. -/
theorem effectively_closed : ∃ bad : List D → Prop, REPred bad ∧
    ∀ a, T.Produces a ↔ ∀ n, ¬ bad (List.ofFn fun i : Fin n => a i) := by
  refine ⟨_, T.forbidden_re, fun a => ?_⟩
  simp [T.produces_iff]

end StrictStability.Table

