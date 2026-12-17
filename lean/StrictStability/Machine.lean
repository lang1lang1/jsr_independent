module

public import StrictStability.MachineCommands

@[expose] public section

/-! Finite control and correctness of the complete local tape compiler. -/

open Turing
noncomputable section
namespace StrictStability.Table.Tape
namespace Machine

variable {Q : Type}

private theorem input_tail (l : List Bool) (n : ℕ) :
    (l.map (fun b => (inputBit b, (none : Option Q))) ++ [empty]).getD n empty =
      ((l.map inputBit).getI n, none) := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x l ih => cases n with
    | zero => rfl
    | succ n => exact ih n

theorem input_picture (A : Control Q) (l : List Bool) (i : ℤ) :
    look (A.initial l) i = picture A.start (Turing.Tape.mk₁ (header :: marker :: l.map inputBit)) 0 i := by
  cases i with
  | negSucc n =>
    simp only [picture, sub_zero, look, Int.negSucc_ne_zero, ↓reduceIte]
    rfl
  | ofNat n =>
    rw [picture, sub_zero]
    change _ = ((Turing.Tape.mk' (ListBlank.mk []) (ListBlank.mk (header :: marker :: l.map inputBit))).nth (n : ℤ), _)
    rw [Turing.Tape.mk'_nth_nat,ListBlank.nth_mk]
    cases n with
    | zero => rfl
    | succ n =>
      rw [ite_eq_right (by change ((n+1 : ℕ) : ℤ) ≠ 0; omega)]
      cases n with
      | zero => rfl
      | succ n => exact input_tail l n

variable {Λ : Type} [Inhabited Λ] (M : TM0.Machine Symbol Λ) {S : Finset Λ}

def restrict (hs : TM0.Supports M S) : Control S where
  start := ⟨default,hs.1⟩
  run q a := (M q.val a).attach.map fun z => (⟨z.val.1, hs.2 z.property q.property⟩, z.val.2)

theorem restrict_run (hs : TM0.Supports M S) {q q' : Λ} (h : q ∈ S)
    (a : Symbol) (s : TM0.Stmt Symbol) (he : M q a = some (q',s)) :
    (restrict M hs).run ⟨q,h⟩ a = some (⟨q',hs.2 he h⟩,s) := by
  simp [restrict, he]

theorem restrict_halt (hs : TM0.Supports M S) {q : Λ} (h : q ∈ S)
    (a : Symbol) (he : M q a = none) : (restrict M hs).run ⟨q,h⟩ a = none := by
  simp [restrict, he]

theorem trace_done (hs : TM0.Supports M S) {c d : TM0.Cfg Symbol Λ}
    (hr : StateTransition.Reaches (TM0.step M) c d) (hd : TM0.step M d = none)
    (hc : c.q ∈ S) (v : List (Node S)) (hp : padded v) (k : ℤ)
    (h : ∀ i, look v i = picture (⟨c.q,hc⟩ : S) c.Tape k i) :
    Done (restrict M hs).rule (output d.Tape.head) (v.map Cell.live) := by
  induction hr using Relation.ReflTransGen.head_induction_on generalizing v k with
  | refl =>
    apply (restrict M hs).finish h
    apply restrict_halt
    simpa [TM0.step] using hd
  | @head c c' hstep _ ih =>
    obtain ⟨⟨q,s⟩,he,rfl⟩ := Option.map_eq_some_iff.mp hstep
    have ha := restrict_run M hs hc _ s he
    let A := restrict M hs
    apply A.proceed h hp ha
    have hnext (i : ℤ) := A.advance_picture _ _ _ k i s ha
    have heq (i : ℤ) := A.shift_look v hp i
    simp only [h, hnext] at heq
    cases s with
    | write a => exact ih (hs.2 he hc) _ (A.shift_pad _ _ _) (k+1) heq
    | move dir =>
      cases dir with
      | left => exact ih (hs.2 he hc) _ (A.shift_pad _ _ _) k heq
      | right => exact ih (hs.2 he hc) _ (A.shift_pad _ _ _) (k+2) heq

theorem execute (hs : TM0.Supports M S) (l : List Bool) (hne : l ≠ []) {d : TM0.Cfg Symbol Λ}
    (hd : d ∈ StateTransition.eval (TM0.step M) (TM0.init (header :: marker :: l.map inputBit))) :
    Done (restrict M hs).rule (output d.Tape.head) (loaded (restrict M hs).rule l) := by
  obtain ⟨hr,ht⟩ := StateTransition.mem_eval.mp hd
  apply (restrict M hs).init_running _ hne
  apply trace_done M hs hr ht hs.1 _ _ 0 (input_picture _ _)
  exact ⟨_ :: _ :: l.map (fun b => (inputBit b, none)), rfl⟩

end Machine

open Machine

theorem compiler_bool : Compiler Bool := by
  intro reject hr
  obtain ⟨Λ,inst,M,S,hs,h⟩ := simulate reject hr
  let A := restrict M hs
  refine ⟨Cell S, inferInstance, A.rule, ?_, ?_, ?_⟩
  · intro l hne
    obtain ⟨d,hd,hy,hn⟩ := h l
    obtain ⟨n,hi,hs',ha⟩ := (execute M hs l hne hd).time
    exact ⟨n,hi,fun h => hs' (hy h),fun h => ha (hn h)⟩
  · simp [Safe,Control.rule,Control.stop,Control.command,empty]
  · intro l hne hn
    obtain ⟨d,hd,_,ha⟩ := h l
    exact (execute M hs l hne hd).accept (ha hn)

end StrictStability.Table.Tape

