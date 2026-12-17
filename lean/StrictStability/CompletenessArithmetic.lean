module

public import StrictStability.CompletenessHard
public import StrictStability.CompletenessRows

@[expose] public section

/-! Exact rational arithmetic for the row-sum test, using positive denominators. -/

namespace StrictStability.Certificate

/-- `(p,n,q)` denotes `(p-n)/(q+1)`. -/
abbrev Q := ℕ × ℕ × ℕ

noncomputable def val (x : Q) : ℝ := ((x.1 : ℝ) - x.2.1) / (x.2.2+1)

def encodeQ (r : ℚ) : Q := (r.num.toNat, (-r.num).toNat, r.den - 1)

theorem val_encodeQ (r : ℚ) : val (encodeQ r) = (r : ℝ) := by
  have he (z : ℤ) : (z.toNat : ℝ) - ((-z).toNat : ℝ) = (z : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg z
  simp only [val, encodeQ, he, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel r.den_pos]
  exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) (Rat.num_div_den r)

def addQ (x y : Q) : Q := (x.1 * (y.2.2+1) + y.1 * (x.2.2+1),
  x.2.1 * (y.2.2+1) + y.2.1 * (x.2.2+1), (x.2.2+1) * (y.2.2+1) - 1)

def mulQ (x y : Q) : Q := (x.1*y.1 + x.2.1*y.2.1, x.1*y.2.1 + x.2.1*y.1,
  (x.2.2+1) * (y.2.2+1) - 1)

def absQ (x : Q) : Q := if x.2.1 ≤ x.1 then x else (x.2.1, x.1, x.2.2)

def ltQ (x y : Q) : Prop := x.1 * (y.2.2+1) + y.2.1 * (x.2.2+1) <
  y.1 * (x.2.2+1) + x.2.1 * (y.2.2+1)

private theorem denominator (x y : ℕ) : (((x+1)*(y+1)-1 : ℕ) : ℝ) + 1 =
    (x+1 : ℝ)*(y+1 : ℝ) := by
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos x) (Nat.succ_pos y))]
  push_cast
  rfl

@[simp] theorem val_addQ (x y : Q) : val (addQ x y) = val x + val y := by
  simp only [val, addQ, denominator]
  push_cast
  field_simp
  ring

@[simp] theorem val_mulQ (x y : Q) : val (mulQ x y) = val x * val y := by
  simp only [val, mulQ, denominator]
  push_cast
  field_simp
  ring

@[simp] theorem val_absQ (x : Q) : val (absQ x) = |val x| := by
  unfold absQ val
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < x.2.2 + 1)]
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rename_i h
    rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr (lt_of_not_ge h))), neg_sub]

theorem ltQ_iff (x y : Q) : ltQ x y ↔ val x < val y := by
  unfold ltQ val
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [show ((x.1 : ℝ) - x.2.1) * (y.2.2 + 1) < ((y.1 : ℝ) - y.2.1) * (x.2.2+1) ↔
        (x.1 : ℝ) * (y.2.2+1) + y.2.1 * (x.2.2+1) <
        (y.1 : ℝ) * (x.2.2+1) + x.2.1 * (y.2.2+1) by constructor <;> intro h <;> linarith]
  norm_cast

section
variable {α : Type} [Primcodable α] {f g : α → Q}

theorem pr_add (hf : Primrec f) (hg : Primrec g) : Primrec fun a => addQ (f a) (g a) := by
  have hfd := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp hf))
  have hgd := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp hg))
  have sum (x y : α → ℕ) (hx : Primrec x) (hy : Primrec y) :
      Primrec fun a => x a * ((g a).2.2+1) + y a * ((f a).2.2+1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hx hgd) (Primrec.nat_mul.comp hy hfd)
  exact (sum _ _ (Primrec.fst.comp hf) (Primrec.fst.comp hg)).pair
    ((sum _ _ (Primrec.fst.comp (Primrec.snd.comp hf)) (Primrec.fst.comp (Primrec.snd.comp hg))).pair
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp hfd hgd) (.const 1)))

theorem pr_mul (hf : Primrec f) (hg : Primrec g) : Primrec fun a => mulQ (f a) (g a) := by
  have hfp := Primrec.fst.comp hf
  have hgp := Primrec.fst.comp hg
  have hfn := Primrec.fst.comp (Primrec.snd.comp hf)
  have hgn := Primrec.fst.comp (Primrec.snd.comp hg)
  have hfd := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp hf))
  have hgd := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp hg))
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hfp hgp) (Primrec.nat_mul.comp hfn hgn)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp hfp hgn) (Primrec.nat_mul.comp hfn hgp)).pair
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp hfd hgd) (.const 1)))

theorem pr_abs (hf : Primrec f) : Primrec fun a => absQ (f a) := by
  have hfp := Primrec.fst.comp hf
  have hfn := Primrec.fst.comp (Primrec.snd.comp hf)
  exact Primrec.ite (Primrec.nat_le.comp hfn hfp) hf
    (hfn.pair (hfp.pair (Primrec.snd.comp (Primrec.snd.comp hf))))

theorem pr_lt (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => val (f a) < val (g a) := by
  have hfp := Primrec.fst.comp hf
  have hgp := Primrec.fst.comp hg
  have hfn := Primrec.fst.comp (Primrec.snd.comp hf)
  have hgn := Primrec.fst.comp (Primrec.snd.comp hg)
  have hfd := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp hf))
  have hgd := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp hg))
  exact (Primrec.nat_lt.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hfp hgd) (Primrec.nat_mul.comp hgn hfd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hgp hfd) (Primrec.nat_mul.comp hfn hgd))).of_eq
    fun a => ltQ_iff _ _

end

def sumQ {n : ℕ} (v : Fin n → Q) : Q := (List.ofFn v).foldr addQ (encodeQ 0)

@[simp] theorem val_sumQ {n : ℕ} (v : Fin n → Q) : val (sumQ v) = ∑ i, val (v i) := by
  induction n with
  | zero => simp [sumQ, val_encodeQ]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => v i.succ)]
    simp [sumQ, List.ofFn_succ]

theorem pr_sum {n : ℕ} {α : Type} [Primcodable α] {f : α → Fin n → Q}
    (hf : ∀ i, Primrec fun a => f a i) : Primrec fun a => sumQ (f a) := by
  exact Primrec.list_foldr (h := fun _ p => addQ p.1 p.2)
    (Primrec.list_ofFn (f := fun i a => f a i) hf) (.const _) (pr_add (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

theorem pr_fin {n : ℕ} {α β : Type} [Primcodable α] [Primcodable β] {f : α → Fin n → β}
    (hf : ∀ i, Primrec fun a => f a i) : Primrec f := by
  exact Primrec.fin_curry.mpr ((Primrec.fin_curry₁ (f := fun i a => f a i)).mpr hf).swap

def dyadicQ (x : Dyadic) : Q := (x.1, 0, 2^x.2 - 1)

theorem pr_dyadic : Primrec dyadicQ :=
  Primrec.fst.pair ((Primrec.const 0).pair
    (Primrec.nat_sub.comp ((fixed_pow_primrec 2).comp .snd) (.const 1)))

@[simp] theorem val_dyadic (x : Dyadic) : val (dyadicQ x) = (dyadicValue x : ℝ) := by
  simp only [val, dyadicQ, Nat.cast_zero, sub_zero, ← Nat.cast_succ, Nat.succ_eq_add_one,
    Nat.sub_add_cancel Nat.one_le_two_pow, dyadicValue]
  push_cast
  rfl

end StrictStability.Certificate


