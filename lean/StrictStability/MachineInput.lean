module

public import StrictStability.TableRealization
public import Mathlib.Computability.TuringMachine.ToPartrec

@[expose] public section

/-! Binary input and the one-output test for the stack machine compiler. -/

open Turing Turing.ToPartrec Turing.PartrecToTM2
noncomputable section
namespace StrictStability.Table.Tape.Machine

def number : List Bool → PosNum
  | [] => .one
  | false :: l => .bit0 (number l)
  | true :: l => .bit1 (number l)

def digit : Bool → Γ'
  | false => .bit0
  | true => .bit1

theorem number_cons (b : Bool) (l : List Bool) :
    (number (b::l) : ℕ) = Nat.bit b (number l) := by
  cases b <;> simp [number, two_mul]

theorem tr_number (l : List Bool) : trNat (number l) = l.map digit ++ [.bit1] := by
  rw [trNat, PosNum.of_to_nat, trNum]
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [number, trPosNum, digit, ih]

def extract (s : ℕ × List Bool) : ℕ × List Bool :=
  if s.1 = 1 then s else (s.1.div2, s.1.bodd :: s.2)

theorem extract_prim : Primrec extract := by
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1)) Primrec.id
    ((Primrec.nat_div2.comp Primrec.fst).pair
      (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.fst) Primrec.snd))

theorem extract_number (l a : List Bool) (n : ℕ) (hn : (number l : ℕ) ≤ n) :
    extract^[n] (number l, a) = (1, l.reverse ++ a) := by
  induction l generalizing n a with
  | nil =>
    have h : extract (1, a) = (1,a) := by simp [extract]
    simpa [number] using Function.iterate_fixed h n
  | cons b l ih =>
    have hp := PosNum.to_nat_pos (number l)
    rw [number_cons] at hn ⊢
    have hbig : (number l : ℕ) < Nat.bit b (number l) := by
      cases b <;> simp only [Nat.bit_true,Nat.bit_false] <;> omega
    cases n with
    | zero => omega
    | succ n =>
      have hne : Nat.bit b (number l) ≠ 1 := by omega
      rw [Function.iterate_succ_apply, show extract (Nat.bit b (number l), a)  = ((number l : ℕ),b::a) by
        simp [extract, hne, Nat.bodd_bit, Nat.div2_bit], ih _ _ (by omega)]
      simp

def unpack (n : ℕ) : List Bool := (extract^[n] (n, [])).2

theorem unpack_prim : Primrec unpack := by
  exact Primrec.snd.comp (Primrec.nat_iterate (h := fun _ => extract) Primrec.id
    (Primrec.id.pair (Primrec.const [])) (extract_prim.comp₂ Primrec₂.right))

theorem unpack_number (l : List Bool) : unpack (number l.reverse) = l := by
  simp [unpack, extract_number _ _ _ le_rfl]

theorem program (reject : List Bool → Prop) (hr : PrimrecPred reject) :
    ∃ c : Code, ∀ l : List Bool, ∃ v : List ℕ, c.eval [number l.reverse] = Part.some v ∧
      (reject l → v = [0]) ∧ (¬ reject l → v = []) := by
  obtain ⟨inst, hp⟩ := hr
  let f : ℕ → ℕ := fun n => cond (decide (reject (unpack n))) 1 0
  have hf : Primrec f := Primrec.cond (hp.comp unpack_prim) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨c,hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf.to_comp)
  refine ⟨.comp (.case .nil .zero) c, fun l => ?_⟩
  have he : c.eval [number l.reverse] = Part.some [f (number l.reverse)] :=
    hc ⟨[number l.reverse],rfl⟩
  simp only [Code.comp_eval, he]
  by_cases h : reject l
  · refine ⟨[0], ?_, fun _ => rfl, fun hn => (hn h).elim⟩
    simp [f, unpack_number, h, Code.case_eval, List.headI]
  · refine ⟨[], ?_, fun hy => (h hy).elim, fun _ => rfl⟩
    simp [f, unpack_number, h, Code.case_eval, List.headI]

end StrictStability.Table.Tape.Machine

