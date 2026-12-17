module

public import StrictStability.TableHistory
public import StrictStability.TableThreshold
public import StrictStability.Encoding

@[expose] public section

/-! Finite forbidden-prefix tests on actual history rows. -/

namespace StrictStability.Table
open Nat.Partrec

variable {D : Type} [Primcodable D]

theorem primrec_site : Primrec₂ site := by
  have hr : Primrec₂ (fun (i : ℕ) (p : ℕ × ℕ) =>
      if i < 2^p.1 then 2*p.2 else 2*i+1) :=
    Primrec.ite (Primrec.nat_lt.comp .fst ((fixed_pow_primrec 2).comp (Primrec.fst.comp .snd)))
      (Primrec.nat_double.comp (Primrec.snd.comp .snd)) (Primrec.nat_double_succ.comp .fst)
  refine ((Primrec.nat_rec (.const 1) hr).of_eq (g := fun i r => site r i) ?_).swap
  intro i r
  induction r <;> simp [site, *]

def depth (w : ℕ) := Nat.findGreatest (fun j => 2^j = w) w

theorem primrec_depth : Primrec depth :=
  Primrec.nat_findGreatest .id (Primrec.eq.comp ((fixed_pow_primrec 2).comp .snd) .fst)

theorem depth_pow (r : ℕ) : depth (2^r) = r := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  exact Nat.findGreatest_spec (P := fun j => 2^j = 2^r) Nat.lt_two_pow_self.le rfl

/-- A history row starts at the index given by its width. -/
def row (h : ℕ → D) (r : ℕ) := List.ofFn fun i : Fin (2^r) => h (2^r + i.val)

def undo (blank : D) (l : List D) :=
  (List.range l.length).map fun i => l.getD (site (depth l.length) i - l.length) blank

theorem primrec_undo (blank : D) : Primrec (undo blank) := by
  exact Primrec.list_map (Primrec.list_range.comp .list_length)
    ((Primrec.list_getD blank).comp .fst (Primrec.nat_sub.comp
      (primrec_site.comp (primrec_depth.comp (Primrec.list_length.comp .fst)) .snd)
      (Primrec.list_length.comp .fst)))

omit [Primcodable D] in
theorem undo_row (blank : D) {a h : ℕ → D} (hh : History a h) (r : ℕ) :
    undo blank (row h r) = List.ofFn fun i : Fin (2^r) => a i := by
  apply List.ext_getElem
  · simp [undo, row]
  intro i hi hi'
  simp only [List.length_ofFn] at hi'
  obtain ⟨hl, hu⟩ := site_bounds r i hi'
  rw [pow_succ] at hu
  simp only [undo, row, List.getElem_map, List.getElem_range, List.length_ofFn, depth_pow]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega)]
  simp only [List.getElem_ofFn, Nat.add_sub_of_le hl, site_decode hh r i hi']

/-- A bounded computation for every prefix up to and including the loaded length. -/
def Rejects (c : Code) (l : List D) : Prop :=
  ∃ i ∈ List.range (l.length+1), (Code.evaln l.length c (Encodable.encode (l.take i))).isSome = true

theorem primrec_rejects (c : Code) : PrimrecPred (Rejects (D := D) c) := by
  have h : PrimrecRel fun i (l : List D) =>
      (Code.evaln l.length c (Encodable.encode (l.take i))).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (((Primrec.list_length.comp .snd).pair (.const c)).pair
        (Primrec.encode.comp (Primrec.list_take.comp .fst .snd))))) (.const true)
  exact h.exists_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp .list_length)) .id

theorem code_for_prefixes {bad : List D → Prop} (hb : REPred bad) :
    ∃ c : Code, ∀ w, bad w ↔ (c.eval (Encodable.encode w)).Dom := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hb)
  refine ⟨c, fun w => ?_⟩
  rw [hc]
  simp [Part.dom_iff_mem]

omit [Primcodable D] in
private theorem take_prefix (a : ℕ → D) {l w : ℕ} (hl : l ≤ w) :
    (List.ofFn fun i : Fin w => a i).take l = List.ofFn fun i : Fin l => a i := by
  apply List.ext_getElem
  · simp [hl]
  · intros; simp

/-- Restarting the bounded check on unbounded reloads recognizes exactly the forbidden prefixes. -/
theorem compile_reloads (blank : D) {bad : List D → Prop} (hb : REPred bad) :
    ∃ reject : List D → Prop, PrimrecPred reject ∧
    ∀ (a h : ℕ → D), History a h → ∀ (load : ℕ → Prop), (∀ n, ∃ r, load r ∧ n ≤ 2^r) →
      ((∀ r, load r → ¬ reject (row h r)) ↔ ∀ l, ¬ bad (List.ofFn fun i : Fin l => a i)) := by
  obtain ⟨c, hc⟩ := code_for_prefixes hb
  refine ⟨fun l => Rejects c (undo blank l), (primrec_rejects c).comp (primrec_undo blank), ?_⟩
  intro a h hh load hload
  simp only [undo_row blank hh, Rejects, List.length_ofFn, List.mem_range, Nat.lt_succ_iff]
  constructor
  · intro hs l hbad
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp ((hc _).mp hbad)
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    obtain ⟨r, hr, hw⟩ := hload (max l k)
    have hl := le_trans (le_max_left _ _) hw
    refine hs r hr ⟨l, hl, ?_⟩
    rw [take_prefix a hl]
    exact Option.isSome_iff_exists.mpr ⟨x, Code.evaln_mono (le_trans (le_max_right _ _) hw) hk⟩
  · rintro hs r _ ⟨l, hl, hrej⟩
    rw [take_prefix a hl] at hrej
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hrej
    exact hs l ((hc _).mpr (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩))

end StrictStability.Table

