module

public import StrictStability.MachineCompile

@[expose] public section

/-! A moving frame for two-sided tapes, with one column of drift per simulated step. -/

open Turing
noncomputable section
namespace StrictStability.Table.Tape.Machine

variable {Q : Type}

abbrev Node (Q : Type) := Symbol × Option Q

def empty : Node Q := (default,none)

structure Control (Q : Type) where
  start : Q
  run : Q → Symbol → Option (Q × TM0.Stmt Symbol)

local instance : Fintype Symbol := Fintype.ofFinite _

inductive Cell (Q : Type) where
  | edge
  | input (b : Bool)
  | prep (a : Symbol)
  | live (a : Node Q)
  | wait (p a : Node Q)
  deriving Fintype

namespace Control
variable (A : Control Q)

def action (x : Node Q) := x.2.bind (fun q => A.run q x.1)

def write (x : Node Q) : Symbol :=
  match A.action x with
  | some (_, .write a) => a
  | _ => x.1

def stay (x : Node Q) : Option Q :=
  match A.action x with
  | some (q, .write _) => some q
  | _ => none

def right (x : Node Q) : Option Q :=
  match A.action x with
  | some (q, .move .right) => some q
  | _ => none

def left (x : Node Q) : Option Q :=
  match A.action x with
  | some (q, .move .left) => some q
  | _ => none

def advance (p x y : Node Q) : Node Q :=
  (A.write x, (A.right p).or ((A.stay x).or (A.left y)))

def update : Cell Q → Cell Q → Cell Q
  | .edge, .input _ => .prep marker
  | .input b, _ => .prep (inputBit b)
  | .edge, .prep _ => .live (header, some A.start)
  | .prep a, _ => .live (a, none)
  | .live x, .live y => .wait x y
  | .edge, .live y => .wait empty y
  | .edge, .wait _ y => .live (A.advance empty empty y)
  | .wait p x, .wait _ y => .live (A.advance p x y)
  | .wait p x, .live y => .live (A.advance p x y)
  | _, _ => .edge

def command : Cell Q → Option Bool
  | .live (_,none) => none
  | .live (a,some q) => some (A.run q a).isNone
  | _ => some false

def stop : Cell Q → Bool
  | .live (a,some q) => (A.run q a).isNone && output a
  | _ => false

def rule : Rule Bool (Cell Q) where
  sentinel := .edge
  blank := .live empty
  input := fun _ b => .input b
  update := fun p x _ => A.update p x
  command := A.command
  stop := A.stop

@[simp] theorem step_cons (p x : Cell Q) (l : List (Cell Q)) :
    sweep A.rule p (x::l) = A.update p x :: sweep A.rule x l := rfl

def pairs (p : Node Q) : List (Node Q) → List (Cell Q)
  | [] => []
  | x :: l => .wait p x :: pairs x l

theorem first_aux (p : Node Q) (l : List (Node Q)) :
    sweep A.rule (.live p) (l.map Cell.live) = pairs p l := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, step_cons, ih]; rfl

theorem first (l : List (Node Q)) :
    step A.rule (l.map Cell.live) = pairs empty l ++ [.live empty] := by
  cases l with
  | nil => rfl
  | cons x l =>
    change sweep A.rule .edge (Cell.live x :: l.map Cell.live) ++ _ = _
    rw [step_cons, first_aux]; rfl

def shifted (p x : Node Q) : List (Node Q) → List (Node Q)
  | [] => [A.advance p x empty, empty]
  | y :: l => A.advance p x y :: shifted x y l

theorem second_aux (p x : Node Q) (l : List (Node Q)) :
    sweep A.rule (.wait p x) (pairs x l ++ [.live empty]) ++ [.live empty] =
      (A.shifted p x l).map Cell.live := by
  induction l generalizing p x with
  | nil => rfl
  | cons y l ih =>
    rw [pairs, List.cons_append, step_cons, List.cons_append, ih]; rfl

theorem second (l : List (Node Q)) (hne : l ≠ []) :
    step A.rule (pairs empty l ++ [.live empty]) = (A.shifted empty empty l).map Cell.live := by
  obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil hne
  change sweep A.rule .edge (.wait empty x :: (pairs x l ++ [.live empty])) ++ [.live empty] = _
  rw [step_cons, List.cons_append, second_aux]; rfl

theorem loaded_eq (l : List Bool) : loaded A.rule l = l.map Cell.input ++ [.live empty] := by
  unfold loaded
  congr 1
  apply List.ext_getElem
  · simp
  · intros; simp; rfl

theorem prep_aux (x : Bool) (l : List Bool) :
    sweep A.rule (.input x) (l.map Cell.input ++ [.live empty]) =
      (.prep (inputBit x)) :: l.map (Cell.prep ∘ inputBit) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [List.map_cons, List.cons_append, step_cons, ih]; rfl

theorem prep_step (l : List Bool) (hne : l ≠ []) :
    step A.rule (loaded A.rule l) = .prep marker :: l.map (Cell.prep ∘ inputBit) ++ [.live empty] := by
  obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [loaded_eq, step, List.map_cons, List.cons_append, step_cons, prep_aux]; rfl

theorem init_aux (a : Symbol) (l : List Bool) :
    sweep A.rule (.prep a) (l.map (Cell.prep ∘ inputBit) ++ [.live empty]) =
      .live (a,none) :: l.map (fun b => Cell.live (inputBit b,none)) := by
  induction l generalizing a with
  | nil => rfl
  | cons y l ih => rw [List.map_cons, List.cons_append, step_cons, Function.comp_apply, ih]; rfl

def initial (l : List Bool) : List (Node Q) :=
  (header,some A.start) :: (marker,none) :: (l.map (fun b => (inputBit b,none)) ++ [empty])

theorem init_step (l : List Bool) :
    step A.rule (.prep marker :: l.map (Cell.prep ∘ inputBit) ++ [.live empty]) =
      (A.initial l).map Cell.live := by
  rw [step, List.cons_append, step_cons, init_aux, initial, List.map_cons, List.map_cons,
    List.map_append, List.map_map]; rfl

end Control
end StrictStability.Table.Tape.Machine

