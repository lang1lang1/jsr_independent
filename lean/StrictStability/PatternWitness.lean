module

public import StrictStability.Witness

@[expose] public section

/-! Critical witnesses with a periodic prescription of allowed letters. -/

open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Pattern

variable {α ι : Type*} {k : ℕ} (I : Fin k → Set α)

abbrev Period := ∀ j, I j

def letters (p : Period I) : List α := List.ofFn fun j => (p j).val

variable [NeZero k]

private theorem split (i : ℤ) : ∃ q : ℤ, ∃ r : Fin k, i = k * q + r.val := by
  have hk : (0 : ℤ) < k := by exact_mod_cast NeZero.pos k
  have hl := Int.emod_nonneg i hk.ne'
  have hu := Int.emod_lt_of_pos i hk
  refine ⟨i / k, ⟨(i % k).toNat, by omega⟩, ?_⟩
  simpa [Int.toNat_of_nonneg hl, add_comm] using (Int.emod_add_mul_ediv i k).symm

private theorem expand (x : ℤ → Period I) : ∃ y : ℤ → α,
    ∀ (i : ℤ) (j : Fin k), y (k * i + j.val) = (x i j).val := by
  choose q r h using (split (k := k))
  refine ⟨fun n => (x (q n) (r n)).val, fun i j => ?_⟩
  let n : ℤ := k * i + j.val
  have he := h n
  have hq : q n = i := by
    have hk : (0 : ℤ) < k := by exact_mod_cast NeZero.pos k
    have hd (t : ℤ) (a : Fin k) : ((k : ℤ) * t + a.val) / k = t := by
      rw [add_comm, Int.add_mul_ediv_left _ _ hk.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    exact (hd (q n) (r n)).symm.trans ((congrArg (· / (k : ℤ)) he.symm).trans (hd i j))
  rw [hq] at he
  have hr : r n = j := Fin.ext (by unfold n at he ⊢; omega)
  change (x (q n) (r n)).val = _
  rw [hq, hr]

omit [NeZero k] in
private theorem aligned {x : ℤ → Period I} {y : ℤ → α}
    (hy : ∀ (i : ℤ) (j : Fin k), y (k * i + j.val) = (x i j).val) (i : ℤ) (n : ℕ) :
    block y (k*i) (k*n) = (block x i n).flatMap (letters I) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have he (t : ℤ) : block y (k*t) k = letters I (x t) := congrArg List.ofFn (funext (hy t))
    rw [Nat.mul_succ, block_add, ih, Nat.cast_mul, ← mul_add, he, block_add, List.flatMap_append]
    simp [block, List.ofFn_succ]

private theorem uniform {x : ℤ → Period I} {y : ℤ → α}
    (hy : ∀ (i : ℤ) (j : Fin k), y (k * i + j.val) = (x i j).val) (hu : UniformlyRecurrent x) :
    UniformlyRecurrent y := by
  intro i n
  obtain ⟨a,r,rfl⟩ := split (k := k) i
  obtain ⟨L,hL⟩ := hu a (r.val+n)
  refine ⟨k * (L+2), fun j => ?_⟩
  obtain ⟨b,s,rfl⟩ := split (k := k) j
  obtain ⟨t,ht,ht',he⟩ := hL (b+1)
  have hl := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℤ) k)
  have hh := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℤ) k)
  simp only [mul_add, mul_one] at hl hh
  refine ⟨k*t + r.val, by omega, ?_, ?_⟩
  · push_cast
    rw [mul_add (k : ℤ) (L : ℤ)]
    omega
  · have hs (u : ℤ) : (((block x u (r.val+n)).flatMap (letters I)).drop r.val).take n =
        block y (k*u + r.val) n := by
      have hm : r.val+n ≤ k*(r.val+n) := Nat.le_mul_of_pos_left _ (NeZero.pos k)
      rw [← aligned I hy, show k*(r.val+n) = r.val+n+(k*(r.val+n)-(r.val+n)) by omega,
        block_add, block_add]
      simp [List.append_assoc]
    rw [← hs t, ← hs a, he]

variable [Fintype ι] [DecidableEq ι] (A : α → Matrix ι ι ℝ)

def family (p : Period I) := wordProd A (letters I p)

omit [NeZero k] in
private theorem prod_periods (w : List (Period I)) :
    wordProd (family I A) w = wordProd A (w.flatMap (letters I)) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change wordProd _ ([p] ++ w) = wordProd A ((p :: w).flatMap _)
    rw [wordProd_append, List.flatMap_cons, wordProd_append, ih]
    simp [family, wordProd]

variable [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]

/-- Criticality for full periods gives the same factor bound even across phase boundaries. -/
theorem critical_witness {D : ℝ} (hd : 1 ≤ D) (hb : ProductBound A D)
    (h : jsr (family I A) = 1) : ∃ y : ℤ → α,
    (∀ (i : ℤ) (j : Fin k), y (k*i + j.val) ∈ I j) ∧ UniformlyRecurrent y ∧
    ∀ i n, 1 / D^2 ≤ ‖wordProd A (block y i n)‖ := by
  let P : List (Period I) → Prop := fun w => ∀ a b c, w.flatMap (letters I) = a ++ b ++ c →
    1 / D^2 ≤ ‖wordProd A b‖
  have hl (n : ℕ) : ∃ w : List (Period I), w.length = n ∧ ∀ a b c, w = a ++ b ++ c → P b := by
    obtain ⟨w,hw,he⟩ := maxNorm_attained (family I A) (n+1)
    have hm : 1 ≤ maxNorm (family I A) (n+1) := le_of_not_gt fun hlt =>
      (ne_of_lt ((jsr_lt_one_iff _).mpr ⟨_, Nat.succ_pos n, hlt⟩)) h
    rw [he, prod_periods] at hm
    refine ⟨w.take n, by simp [hw], fun a b c habc u v z huvz => ?_⟩
    apply factor_lower A (zero_lt_one.trans_le hd) hb (a.flatMap (letters I) ++ u) v
      (z ++ (c ++ w.drop n).flatMap (letters I))
    have hw' : w = a ++ b ++ (c ++ w.drop n) := by rw [← List.append_assoc, ← habc, List.take_append_drop]
    conv at hm => rhs; arg 1; arg 2; rw [hw']
    simpa only [List.flatMap_append, huvz, List.append_assoc] using hm
  obtain ⟨x,hx,hu⟩ := recurrent_of_long_words P hl
  obtain ⟨y,hy⟩ := expand I x
  refine ⟨y, fun i j => by rw [hy]; exact (x i j).property, uniform I hy hu, fun i n => ?_⟩
  obtain ⟨t,r,rfl⟩ := split (k := k) i
  have hm : r.val+n ≤ k*(r.val+n) := Nat.le_mul_of_pos_left _ (NeZero.pos k)
  have he := aligned I hy t (r.val+n)
  rw [show k*(r.val+n) = r.val+n+(k*(r.val+n)-(r.val+n)) by omega, block_add, block_add] at he
  exact hx t (r.val+n) _ _ _ he.symm

omit [NeZero k] in
/-- Arbitrarily long products of complete periods bounded away from zero force criticality. -/
theorem critical_of_periods {D c : ℝ} (hd : 1 ≤ D) (hb : ProductBound A D) (hc : 0 < c)
    (hl : ∀ N : ℕ, ∃ w : List (Period I), N ≤ w.length ∧ c ≤ ‖wordProd A (w.flatMap (letters I))‖) :
    jsr (family I A) = 1 := by
  apply critical_of_long_products _ (zero_lt_one.trans_le hd) _ hc
  · simpa only [prod_periods] using hl
  · intro w
    rw [prod_periods]
    exact hb _

end StrictStability.Pattern

