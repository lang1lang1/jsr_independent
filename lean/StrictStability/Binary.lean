module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Bits

@[expose] public section

/-! Encoding a signed numerator and a positive denominator in ordinary binary. -/

namespace StrictStability

private def digitStep (state : ℕ × List Bool) : ℕ × List Bool :=
  if state.1 = 0 then state else (state.1.div2, state.2 ++ [state.1.bodd])

private theorem primrec_digitStep : Primrec digitStep :=
  Primrec.ite (Primrec.eq.comp .fst (.const 0)) .id
    ((Primrec.nat_div2.comp .fst).pair
      (Primrec.list_concat.comp .snd (Primrec.nat_bodd.comp .fst)))

private theorem bits_step {n : ℕ} (hn : n ≠ 0) : n.bits = n.bodd :: n.div2.bits := by
  have h : n.div2 = 0 → n.bodd = true := by
    intro hd
    have hv := Nat.bodd_add_div2 n
    cases he : n.bodd with
    | false => simp [hd, he] at hv; exact (hn hv.symm).elim
    | true => rfl
  simpa only [Nat.bit_bodd_div2] using Nat.bits_append_bit n.div2 n.bodd h

private theorem digits_spec (k n : ℕ) (l : List Bool) (h : n ≤ k) :
    digitStep^[k] (n, l) = (0, l ++ n.bits) := by
  induction k generalizing n l with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hn : n = 0
    · subst n
      exact ih 0 l (Nat.zero_le _)
    · rw [show digitStep (n, l) = (n.div2, l ++ [n.bodd]) by simp [digitStep, hn],
        ih _ _ (by have := Nat.binaryRec_decreasing hn; omega), bits_step hn]
      simp

theorem primrec_bits : Primrec Nat.bits := by
  have h : Primrec fun n : ℕ => digitStep^[n] (n, []) :=
    Primrec.nat_iterate .id (Primrec.id.pair (.const [])) (primrec_digitStep.comp₂ .right)
  exact (Primrec.snd.comp h).of_eq fun n => by simp [digits_spec n n [] le_rfl]

/-- Most significant bit first, with a single zero digit for zero. -/
def binary (n : ℕ) : List Bool := if n = 0 then [false] else n.bits.reverse

theorem primrec_binary : Primrec binary :=
  Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const [false])
    (Primrec.list_reverse.comp primrec_bits)

theorem binary_round_trip (n : ℕ) : (binary n).reverse.foldr Nat.bit 0 = n := by
  have aux (m : ℕ) : m.bits.foldr Nat.bit 0 = m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hz : m = 0
      · simp [hz]
      · rw [bits_step hz, List.foldr_cons, ih _ (Nat.binaryRec_decreasing hz), Nat.bit_bodd_div2]
  by_cases h : n = 0
  · subst n; rfl
  · simpa [binary, h] using aux n

/-- The sign bit is true for a negative numerator. -/
abbrev Fraction := Bool × ℕ × ℕ
abbrev BitsFraction := Bool × List Bool × List Bool
abbrev RawInput := ℕ × List (List (List Fraction))
abbrev Input := List Bool × List (List (List BitsFraction))

def writeFraction (q : Fraction) : BitsFraction := (q.1, binary q.2.1, binary q.2.2)

def writeInput (s : RawInput) : Input :=
  (binary s.1, s.2.map (List.map (List.map writeFraction)))

theorem primrec_writeInput : Primrec writeInput := by
  have mapList {α β : Type} [Primcodable α] [Primcodable β] {g : α → β} (hg : Primrec g) :
      Primrec (List.map g) := Primrec.list_map .id (hg.comp₂ .right)
  have h : Primrec writeFraction := Primrec.fst.pair
    ((primrec_binary.comp (Primrec.fst.comp .snd)).pair (primrec_binary.comp (Primrec.snd.comp .snd)))
  exact (primrec_binary.comp Primrec.fst).pair ((mapList (mapList (mapList h))).comp Primrec.snd)

end StrictStability
