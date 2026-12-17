module

public import StrictStability.Reader
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import Mathlib.Tactic.Ring

@[expose] public section

namespace StrictStability.Reader

/-- `true` denotes the positive sign. -/
def mulSign (a b : Bool) := a == b

abbrev Vertex := Phase × Bool
abbrev Choice := Vertex × Bool
abbrev Track (d : ℕ) := Fin 5 ⊕ Fin d ⊕ Fin d

def target (c : Choice) : Vertex := (c.1.1 + 1, mulSign c.1.2 c.2)

def deltaX (c : Choice) : ℕ := if c.1.1.val % 2 = 0 then if (target c).2 then 3 else 1 else 2

def deltaY (c : Choice) : ℕ := if c.1.1.val % 2 = 0 then 2 else if (target c).2 then 3 else 1

variable {d : ℕ}

def len (c : Choice) : Track d → ℕ
  | .inl i => ![deltaX c, deltaX c + 2 * deltaY c, deltaY c,
      deltaY c + 2 * deltaX c, deltaY c + 2] i
  | .inr (.inl _) => deltaX c
  | .inr (.inr _) => deltaY c

theorem lengths (c : Choice) (i : Track d) : 1 ≤ len c i ∧ len c i ≤ 8 := by
  rcases i with i | i | i
  · exact (by decide : ∀ c : Choice, ∀ i : Fin 5,
      1 ≤ @len 0 c (.inl i) ∧ @len 0 c (.inl i) ≤ 8) c i
  · exact (by decide : ∀ c, 1 ≤ deltaX c ∧ deltaX c ≤ 8) c
  · exact (by decide : ∀ c, 1 ≤ deltaY c ∧ deltaY c ≤ 8) c

theorem track_count (d : ℕ) : 1 + Fintype.card (Track d) = 6 + 2*d := by
  simp [Track]; omega

theorem total_length (c : Choice) (d : ℕ) :
    1 + ∑ i : Track d, len c i = 3 + (4+d)*deltaX c + (5+d)*deltaY c := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Fin.sum_univ_succ, len]
  ring

theorem length_bound (c : Choice) (d : ℕ) : 1 + ∑ i : Track d, len c i ≤ 26 + 5*d := by
  rw [total_length]
  have h : (deltaX c = 1 ∧ deltaY c = 2) ∨ (deltaX c = 3 ∧ deltaY c = 2) ∨
      (deltaX c = 2 ∧ deltaY c = 1) ∨ (deltaX c = 2 ∧ deltaY c = 3) := by
    unfold deltaX deltaY; split <;> split <;> simp
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> omega

abbrev RawEdge (d : ℕ) := Σ c : Choice, (i : Track d) → Fin (len c i) → Bool

theorem raw_bound (d : ℕ) : Fintype.card (RawEdge d) ≤ 8 * 2^(26 + 5*d) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Choice, 2^(25 + 5*d) := by
      apply Finset.sum_le_sum
      intro c _
      rw [Fintype.card_pi]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right (by decide) (by have := length_bound c d; omega)
    _ = 8 * 2^(26 + 5*d) := by
      rw [show 26 + 5*d = 25 + 5*d + 1 by omega, pow_succ]
      simp [Choice, Vertex, Phase]; ring

def firstSign (e : RawEdge d) (i : Track d) : Bool := e.2 i ⟨0, (lengths e.1 i).1⟩

def hx (e : RawEdge d) := firstSign e (.inl 0)
def hy (e : RawEdge d) := firstSign e (.inl 2)
def p (e : RawEdge d) := mulSign (hx e) (firstSign e (.inl 1))
def q (e : RawEdge d) := mulSign (hy e) (firstSign e (.inl 3))

def typeA (e : RawEdge d) : Prop := e.1.2 = true ∧ p e = true
def typeB (e : RawEdge d) : Prop := e.1.2 = false ∧ q e = true
def typeC (e : RawEdge d) : Prop := p e = false ∧ q e = false ∧ e.1.2 = mulSign (hx e) (hy e)

def U (e : RawEdge d) (i : Fin d) := mulSign (hx e) (firstSign e (.inr (.inl i)))
def V (e : RawEdge d) (i : Fin d) := mulSign (hy e) (firstSign e (.inr (.inr i)))

variable {B D : Type} (T : Table B D) (read : (Fin d → Bool) → Option (Phase × B))

def compareNext (a b : Phase × B) : Prop :=
  Step a.1 b.1 ∧ (b.1 = a.1 + 1 → T.next a.2 b.2)

def compareChild (a b : Phase × B) : Prop :=
  (b.1 = 2 * a.1 → T.left a.2 b.2) ∧ (b.1 = 2 * a.1 + 1 → T.right a.2 b.2)

/-- The finite edge predicate. Only the first signs and the source vertex enter. -/
def Allows (e : RawEdge d) (a : Phase × B) : Prop :=
  (e.1.1.1 = 1 → typeA e) ∧ (e.1.1.1 = 3 → typeB e) ∧
  ((typeA e ∧ read (U e) = some a ∧
      (firstSign e (.inl 3) ≠ hx e → ∃ b, read (V e) = some b ∧ compareNext T a b) ∧
      (hy e = e.1.2 → firstSign e (.inl 4) = !e.1.2 →
        ∃ b, read (V e) = some b ∧ compareChild T a b)) ∨
    (typeB e ∧ read (V e) = some a) ∨
    (typeC e ∧ U e = V e ∧ read (U e) = some a ∧ firstSign e (.inl 4) = hy e ∧
      (e.1.1.1 = 2 → a.1 = 0 ∧ T.root a.2 ∧ T.left a.2 a.2)))

theorem unique_label (e : RawEdge d) {a b : Phase × B}
    (ha : Allows T read e a) (hb : Allows T read e b) : a = b := by
  unfold Allows typeA typeB typeC at ha hb
  grind

abbrev Edge := {e : RawEdge d // ∃ a, Allows T read e a}

noncomputable def label (e : Edge T read) : Phase × B := Classical.choose e.2

noncomputable def output (e : Edge T read) : D := T.output (label T read e).2

theorem edge_bound [Fintype (Edge T read)] : Fintype.card (Edge T read) ≤ 8 * 2^(26 + 5*d) :=
  (Fintype.card_subtype_le _).trans (raw_bound d)

end StrictStability.Reader


