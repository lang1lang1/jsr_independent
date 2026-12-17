module

public import StrictStability.Problem

@[expose] public section

/-! Effective serialization of a rational matrix pencil evaluated at reciprocal integers. -/

namespace StrictStability
open Nat.Partrec

/-- Signed numerator of a difference of naturals, including zero. -/
def fraction (p n q : ℕ) : Fraction :=
  if n ≤ p then (false, p - n, q) else (true, n - p, q)

@[simp] theorem fraction_den (p n q : ℕ) : (fraction p n q).2.2 = q := by
  unfold fraction
  split <;> rfl

theorem value_fraction (p n q : ℕ) : value (fraction p n q) = ((p : ℚ) - n) / q := by
  unfold fraction
  split
  · rename_i h
    simp [value, Nat.cast_sub h]
  · rename_i h
    simp [value, Nat.cast_sub (le_of_not_ge h)]

def entry (a b : ℚ) (q : ℕ) : Fraction :=
  fraction (a.num.toNat * b.den * q + b.num.toNat * a.den)
    ((-a.num).toNat * b.den * q + (-b.num).toNat * a.den) (a.den * b.den * q)

theorem entry_den (a b : ℚ) {q : ℕ} (hq : 0 < q) : 0 < (entry a b q).2.2 := by
  rw [entry, fraction_den]
  exact Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) hq

theorem value_entry (a b : ℚ) {q : ℕ} (hq : 0 < q) :
    value (entry a b q) = a + (1 / (q : ℚ)) * b := by
  have cast (z : ℤ) : (z.toNat : ℚ) - ((-z).toNat : ℚ) = (z : ℚ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg z
  rw [entry, value_fraction]
  push_cast
  have ad : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have bd : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  have qd : (q : ℚ) ≠ 0 := by positivity
  calc
    _ = (a.num : ℚ) / a.den + (1 / (q : ℚ)) * ((b.num : ℚ) / b.den) := by
      rw [← cast a.num, ← cast b.num]
      field_simp
      ring
    _ = _ := by rw [Rat.num_div_den, Rat.num_div_den]

theorem primrec_entry (a b : ℚ) : Primrec (entry a b) := by
  let p := fun q : ℕ => a.num.toNat * b.den * q + b.num.toNat * a.den
  let n := fun q : ℕ => (-a.num).toNat * b.den * q + (-b.num).toNat * a.den
  let d := fun q : ℕ => a.den * b.den * q
  have hp : Primrec p := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _)
  have hn : Primrec n := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _)
  have hd : Primrec d := Primrec.nat_mul.comp (.const _) .id
  exact Primrec.ite (Primrec.nat_le.comp hn hp)
    ((Primrec.const false).pair ((Primrec.nat_sub.comp hp hn).pair hd))
    ((Primrec.const true).pair ((Primrec.nat_sub.comp hn hp).pair hd))

theorem fixed_pow_primrec (b : ℕ) : Primrec fun n : ℕ => b ^ n := by
  have h : Primrec₂ (fun (_ x : ℕ) => x * b) :=
    Primrec.nat_mul.comp Primrec.snd (Primrec.const b)
  apply (Primrec.nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

def index (c : Code) : ℕ := Encodable.encode c + 1

def denominator (c : Code) : ℕ := 2 ^ (4 ^ index c)

theorem primrec_denominator : Primrec denominator :=
  (fixed_pow_primrec 2).comp ((fixed_pow_primrec 4).comp (Primrec.succ.comp Primrec.encode))

theorem denominator_pos (c : Code) : 0 < denominator c := by
  unfold denominator
  positivity

variable {d k : ℕ}

def pencil (B C : Fin k → Square d ℚ) (t : ℚ) : Fin k → Square d ℚ :=
  fun l => B l + t • C l

def instances (B C : Fin k → Square d ℚ) (c : Code) (l : Fin k) : Square d Fraction :=
  Matrix.of fun i j => entry (B l i j) (C l i j) (denominator c)

theorem instances_primrec (B C : Fin k → Square d ℚ) :
    Primrec fun c => serialize (instances B C c) := by
  refine primrec_writeInput.comp (g := fun c => raw (instances B C c)) ?_
  refine Primrec.pair (Primrec.const d) ?_
  refine Primrec.list_ofFn (f := fun l c => rows (instances B C c l)) fun l => ?_
  refine Primrec.list_ofFn (f := fun i c => List.ofFn fun j => instances B C c l i j) fun i => ?_
  refine Primrec.list_ofFn (f := fun j c => instances B C c l i j) fun j => ?_
  exact (primrec_entry (B l i j) (C l i j)).comp primrec_denominator

theorem instances_decode (B C : Fin k → Square d ℚ) (c : Code) :
    (fun l => (instances B C c l).map value) = pencil B C (1 / (denominator c : ℚ)) := by
  funext l
  ext i j
  exact value_entry (B l i j) (C l i j) (denominator_pos c)

end StrictStability
