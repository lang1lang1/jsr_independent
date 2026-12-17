module

public import StrictStability.TableChildren
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace StrictStability.Table.Tape

variable {D C : Type} (M : Rule D C)

/-- A finite accepting computation, stopping as soon as the next load is ordered. -/
inductive Ready : Bool → List C → Prop where
  | load {l} : Safe M true l → Ready true l
  | more {b l} : Safe M false l → Ready b (step M l) → Ready false l

structure Accepts (reject : List D → Prop) : Prop where
  blank : Safe M true [M.blank]
  input : ∀ l : List D, l ≠ [] → ¬ reject l → ∃ b, Ready M b (loaded M l)

structure Frame (r : ℕ) where
  l : List C
  L : Layout (2^r) l.length
  b : Bool
  ready : Ready M b l

variable {M} {a h : ℕ → D} {reject : List D → Prop} {r : ℕ}

def Frame.atSite (a h : ℕ → D) (f : Frame M r) := display M a h f.l f.L f.b

theorem Frame.safe (f : Frame M r) : Safe M f.b f.l := by
  obtain ⟨l,L,b,hr⟩ := f
  cases hr with
  | load h => exact h
  | more h _ => exact h

def Linked (a h : ℕ → D) (f : Frame M r) (g : Frame M (r+1)) :=
  ∀ i < 2^r, Left M (f.atSite a h i) (g.atSite a h (2*i)) ∧
    Right M (f.atSite a h i) (g.atSite a h (2*i+1))

theorem Frame.extend (hh : History a h) (ha : Accepts M reject)
    (hp : ∀ n, ¬ reject (row h n)) (f : Frame M r) : ∃ g, Linked a h f g := by
  have hw : 0 < 2^r := Nat.pow_pos (by decide)
  have hn : ∃ b, Ready M b (if f.b then loaded M (row h r) else step M f.l) := by
    obtain ⟨l,L,b,hr⟩ := f
    cases hr with
    | load _ => exact ha.input _ (List.ne_nil_of_length_pos (by simp [row])) (hp r)
    | more _ he => exact ⟨_, he⟩
  obtain ⟨b,hb⟩ := hn
  obtain ⟨L,hL⟩ := display_next (M := M) (b := f.b) (b' := b) hh hw f.L
    (l' := if f.b then loaded M (row h r) else step M f.l) rfl
  exact ⟨⟨_, L, b, hb⟩, hL⟩

end StrictStability.Table.Tape


