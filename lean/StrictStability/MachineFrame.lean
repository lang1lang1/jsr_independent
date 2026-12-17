module

public import StrictStability.MachineLocal

@[expose] public section

/-! The moving frame represents the entire tape, with blank padding on both sides. -/

open Turing
noncomputable section
namespace StrictStability.Table.Tape.Machine
variable {Q : Type}

def look (l : List (Node Q)) : ℤ → Node Q
  | .ofNat n => l.getD n empty
  | .negSucc _ => empty

def padded (l : List (Node Q)) : Prop := ∃ v, l = v ++ [empty]

theorem padded.ne {l : List (Node Q)} (h : padded l) : l ≠ [] := by
  obtain ⟨v,rfl⟩ := h; simp

theorem look_neg (l : List (Node Q)) {i : ℤ} (hi : i < 0) : look l i = empty := by
  cases i with
  | ofNat n => change (n : ℤ) < 0 at hi; omega
  | negSucc n => rfl

theorem look_mem {l : List (Node Q)} {i : ℤ} (h : look l i ≠ empty) : look l i ∈ l := by
  cases i with
  | negSucc n => exact (h rfl).elim
  | ofNat n =>
    simp only [look, List.getD] at h ⊢
    cases he : l[n]? with
    | none => simp [he] at h
    | some a => exact List.mem_of_getElem? he

theorem mem_look {l : List (Node Q)} {a : Node Q} (h : a ∈ l) : ∃ i, look l i = a := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  exact ⟨.ofNat i, by simp [look, List.getD, hi, he]⟩

namespace Control
variable (A : Control Q)

theorem shift_pad (p x : Node Q) (l : List (Node Q)) : padded (A.shifted p x l) := by
  induction l generalizing p x with
  | nil => exact ⟨[_],rfl⟩
  | cons y l ih =>
    obtain ⟨v,hv⟩ := ih x y
    rw [shifted, hv]; exact ⟨_ :: v, rfl⟩

theorem shift_get (p x : Node Q) (l : List (Node Q)) (h : padded (x :: l)) (n : ℕ) :
    (A.shifted p x l).getD n empty = A.advance ((p :: x :: l).getD n empty)
      ((x :: l).getD n empty) (l.getD n empty) := by
  induction l generalizing p x n with
  | nil =>
    obtain ⟨v,hv⟩ := h
    cases v with
    | nil =>
      have he : x = empty := List.cons.inj hv |>.1
      subst x
      cases n with
      | zero => rfl
      | succ n => cases n <;> rfl
    | cons a v => simp at hv
  | cons y l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      apply ih x y _ n
      obtain ⟨v,hv⟩ := h
      cases v with
      | nil => simp at hv
      | cons a v => exact ⟨v,(List.cons.inj hv).2⟩

theorem shift_look (l : List (Node Q)) (h : padded l) (i : ℤ) :
    look (A.shifted empty empty l) i = A.advance (look l (i-2)) (look l (i-1)) (look l i) := by
  cases i with
  | negSucc n =>
    rw [look_neg _ (by omega), look_neg _ (by omega), look_neg _ (by omega), look_neg _ (by omega)]
    rfl
  | ofNat n =>
    have hp : padded (empty :: l) := by obtain ⟨v,rfl⟩ := h; exact ⟨empty :: v, rfl⟩
    rw [look, shift_get _ _ _ _ hp]
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [show Int.ofNat (n+1+1) - 2 = Int.ofNat n by change ((n+1+1 : ℕ) : ℤ) - 2 = n; omega,
          show Int.ofNat (n+1+1) - 1 = Int.ofNat (n+1) by change ((n+1+1 : ℕ) : ℤ) - 1 = ((n+1 : ℕ) : ℤ); omega]
        rfl

end Control

def picture (q : Q) (t : Turing.Tape Symbol) (k i : ℤ) : Node Q :=
  (t.nth (i-k), if i = k then some q else none)

theorem picture_head (q : Q) (t : Turing.Tape Symbol) (k : ℤ) :
    picture q t k k = (t.head,some q) := by simp [picture]

namespace Control
variable (A : Control Q)

theorem picture_action (q : Q) (t : Turing.Tape Symbol) (k i : ℤ) :
    A.action (picture q t k i) = if i = k then A.run q t.head else none := by
  by_cases h : i = k
  · subst i; rw [picture_head, ite_eq_left rfl]; rfl
  · simp [action, picture, h]

theorem advance_picture (q q' : Q) (t : Turing.Tape Symbol) (k i : ℤ) (s : TM0.Stmt Symbol)
    (h : A.run q t.head = some (q',s)) :
    A.advance (picture q t k (i-2)) (picture q t k (i-1)) (picture q t k i) =
      match s with
      | .write a => picture q' (t.write a) (k+1) i
      | .move .right => picture q' (t.move .right) (k+2) i
      | .move .left => picture q' (t.move .left) k i := by
  simp only [advance, write, stay, left, right, picture_action, h]
  cases s with
  | write a =>
    simp only [picture, Turing.Tape.write_nth]
    rw [show i - 1 - k = i - (k + 1) by omega]
    split_ifs <;> first | rfl | omega
  | move d =>
    cases d <;> simp only [picture, Turing.Tape.move_left_nth, Turing.Tape.move_right_nth]
    · rw [show i - 1 - k = i - k - 1 by omega]
      split_ifs <;> rfl
    · rw [show i - 1 - k = i - (k + 2) + 1 by omega]
      split_ifs <;> first | rfl | omega

end Control
end StrictStability.Table.Tape.Machine


