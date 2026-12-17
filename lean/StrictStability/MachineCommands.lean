module

public import StrictStability.MachineFrame

@[expose] public section

/-! Commands and stopping times along local simulations. -/

open Turing
noncomputable section
namespace StrictStability.Table.Tape.Machine

variable {C : Type} {M : Rule Bool C} {l : List C} {b : Bool}

def Running (M : Rule Bool C) (l : List C) :=
  Safe M false l ∧ ∃ c ∈ l, M.command c = some false

inductive Done (M : Rule Bool C) (b : Bool) : List C → Prop
  | halt {l : List C} : (b = true → ∃ c ∈ l, M.stop c = true) →
      (b = false → Safe M true l ∧ ∃ c ∈ l, M.command c = some true) → Done M b l
  | more {l : List C} : Running M l → Done M b (step M l) → Done M b l

theorem Done.accept (h : Done M b l) (hb : b = false) : ∃ a, Ready M a l := by
  induction h with
  | halt _ ha => exact ⟨true,.load (ha hb).1⟩
  | more hr _ ih => obtain ⟨a,ha⟩ := ih; exact ⟨false,.more hr.1 ha⟩

theorem Done.time (h : Done M b l) : ∃ n : ℕ,
    (∀ i < n, ∃ c ∈ (step M)^[i] l, M.command c = some false) ∧
    (b = true → ∃ c ∈ (step M)^[n] l, M.stop c = true) ∧
    (b = false → ∃ c ∈ (step M)^[n] l, M.command c = some true) := by
  induction h with
  | halt hs ha => exact ⟨0,by simp,hs,fun hb => (ha hb).2⟩
  | more hr _ ih =>
    obtain ⟨n,hi,hs,ha⟩ := ih
    refine ⟨n+1, ?_,hs,ha⟩
    rintro (_|i) hj
    · exact hr.2
    · exact hi i (by omega)

namespace Control
variable {Q : Type} (A : Control Q)

theorem run_pair (l : List (Node Q)) (hne : l ≠ []) :
    Running A.rule (pairs empty l ++ [.live empty]) := by
  have h (p : Node Q) (v : List (Node Q)) (c : Cell Q) (hc : c ∈ pairs p v) :
      A.stop c = false ∧ A.command c = some false := by
    induction v generalizing p with
    | nil => simp [pairs] at hc
    | cons x v ih =>
      rw [pairs, List.mem_cons] at hc
      rcases hc with rfl|hc
      · exact ⟨rfl,rfl⟩
      · exact ih _ hc
  constructor
  · intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨hs,hc⟩ := h _ _ _ hc
      exact ⟨hs,by change ∀ a ∈ A.command c, false = a; simp [hc,eq_comm]⟩
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨rfl,by simp [rule,command,empty]⟩
  · obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨.wait empty x, by simp [pairs],rfl⟩

theorem init_running (l : List Bool) (hne : l ≠ []) {b : Bool}
    (h : Done A.rule b ((A.initial l).map Cell.live)) : Done A.rule b (loaded A.rule l) := by
  apply Done.more
  · rw [loaded_eq]
    obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨?_,.input x,by simp,rfl⟩
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp hc
      simp [rule,stop,command]
    · obtain rfl := List.mem_singleton.mp hc; simp [rule,stop,command,empty]
  rw [prep_step _ _ hne]
  apply Done.more
  · refine ⟨?_,.prep marker,by simp,rfl⟩
    intro c hc
    simp only [List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hc
    rcases hc with (rfl|⟨y,_,rfl⟩)|rfl <;> simp [rule,stop,command,empty]
  rw [init_step]; exact h

theorem head_mem {q : Q} {t : Turing.Tape Symbol} {k : ℤ} {v : List (Node Q)}
    (e : ∀ i, look v i = picture q t k i) : Cell.live (t.head,some q) ∈ v.map Cell.live := by
  have he := (e k).trans (picture_head q t k)
  exact List.mem_map.mpr ⟨look v k,look_mem (by rw [he]; simp [empty]),congrArg Cell.live he⟩

theorem safety {q : Q} {t : Turing.Tape Symbol} {k : ℤ} {v : List (Node Q)}
    (e : ∀ i, look v i = picture q t k i) (hs : A.stop (.live (t.head,some q)) = false) :
    Safe A.rule (A.run q t.head).isNone (v.map Cell.live) := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  obtain ⟨i,rfl⟩ := mem_look hx
  rw [e]
  by_cases hi : i = k
  · subst i; rw [picture_head]; exact ⟨hs,by simp [rule,command]⟩
  · simp [picture,hi,rule,stop,command]

theorem finish {q : Q} {t : Turing.Tape Symbol} {k : ℤ} {v : List (Node Q)}
    (e : ∀ i, look v i = picture q t k i) (hs : A.run q t.head = none) :
    Done A.rule (output t.head) (v.map Cell.live) := by
  apply Done.halt
  · intro hb; exact ⟨_,head_mem e,by simp [rule,stop,hs,hb]⟩
  · intro hb
    have ha := A.safety e (by simp [stop,hs,hb])
    exact ⟨by simpa [hs] using ha,_,head_mem e,by simp [rule,command,hs]⟩

theorem proceed {q q' : Q} {t : Turing.Tape Symbol} {k : ℤ} {v : List (Node Q)}
    (e : ∀ i, look v i = picture q t k i) (hp : padded v) {s : TM0.Stmt Symbol}
    (hs : A.run q t.head = some (q',s)) {b : Bool}
    (hn : Done A.rule b ((A.shifted empty empty v).map Cell.live)) :
    Done A.rule b (v.map Cell.live) := by
  apply Done.more
  · have ha := A.safety e (by simp [stop,hs])
    exact ⟨by simpa [hs] using ha,_,head_mem e,by simp [rule,command,hs]⟩
  rw [first]
  apply Done.more (A.run_pair _ hp.ne)
  rw [second _ _ hp.ne]; exact hn

end Control
end StrictStability.Table.Tape.Machine


