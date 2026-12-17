module

public import StrictStability.MachineInput

@[expose] public section

/-! A finitely supported single-tape machine with a fixed two-symbol header. -/

open Turing Turing.ToPartrec Turing.PartrecToTM2
noncomputable section
namespace StrictStability.Table.Tape.Machine

local instance : Fintype K' := ⟨{.main, .rev, .aux, .stack}, by intro k; cases k <;> simp⟩
abbrev Symbol := TM2to1.Γ' K' (fun _ => Γ')
instance : Finite Symbol := by unfold Symbol TM2to1.Γ'; infer_instance

def symbol (b : Bool) (a : Γ') : Symbol := (b, Function.update (fun _ => none) K'.main (some a))

def header : Symbol := symbol true .cons
def marker : Symbol := symbol false .bit1
def inputBit (b : Bool) : Symbol := symbol false (digit b)
def output (s : Symbol) : Bool := (s.2 K'.main).isSome

theorem format (l : List Bool) :
    TM2to1.trInit (Γ := fun _ : K' => Γ') .main (trList [number l.reverse]) =
      header :: marker :: l.map inputBit := by
  have e : (trList [number l.reverse]).reverse = Γ'.cons :: Γ'.bit1 :: l.map digit := by simp [tr_number, List.map_reverse]
  unfold TM2to1.trInit
  rw [e]
  change header :: marker :: (l.map digit).map (symbol false) = _
  rw [List.map_map]; rfl

theorem stack_eval (c : Code) (v w : List ℕ) (h : c.eval v = Part.some w) :
    letI : Inhabited Λ' := ⟨trNormal c .halt⟩
    trList w ∈ TM2.eval tr .main (trList v) := by
  let inst : Inhabited Λ' := ⟨trNormal c .halt⟩
  have hi : TM2.init (Γ := fun _ : K' => Γ') .main (trList v) = init c v := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k; cases k <;> rfl
  change trList w ∈ (StateTransition.eval (TM2.step tr) (TM2.init .main (trList v))).map (fun s => s.stk .main)
  rw [hi, tr_eval, h]
  rw [Part.map_eq_map, Part.map_some]
  change trList w ∈ Part.some (trList w)
  exact Part.mem_some (trList w)

theorem simulate (reject : List Bool → Prop) (hr : PrimrecPred reject) :
    ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Symbol Λ) (S : Finset Λ),
      TM0.Supports M S ∧ ∀ l : List Bool,
        ∃ c ∈ StateTransition.eval (TM0.step M) (TM0.init (header :: marker :: l.map inputBit)),
          (reject l → output c.Tape.head = true) ∧ (¬reject l → output c.Tape.head = false) := by
  obtain ⟨c,hc⟩ := program reject hr
  let inst : Inhabited Λ' := ⟨trNormal c .halt⟩
  have hs := TM1to0.tr_supports _ (TM2to1.tr_supports tr (tr_supports c .halt))
  refine ⟨_,inferInstance,_,_,hs,fun l => ?_⟩
  obtain ⟨v,he,hy,hn⟩ := hc l
  have hm := stack_eval c _ _ he
  have hd := (TM2to1.tr_eval_dom tr .main _).mpr (Part.dom_iff_mem.mpr ⟨_,hm⟩)
  obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨S,L,hl,hS,hout⟩ := TM2to1.tr_eval tr .main _ hu hm
  rw [← TM1to0.tr_eval, format] at hu
  obtain ⟨d,hd,heq⟩ := (Part.mem_map_iff _).mp hu
  have ho := congrArg (fun x => ListBlank.nth x 0) (hS .main)
  rw [proj_map_nth, hout, ← TM2to1.addBottom_nth_snd, hl, ← heq, Turing.Tape.right₀_nth] at ho
  change d.Tape.head.2 K'.main = _ at ho
  refine ⟨d,hd,fun h => ?_,fun h => ?_⟩
  · rw [output, ho, hy h]; rfl
  · rw [output, ho, hn h]; rfl

end StrictStability.Table.Tape.Machine



