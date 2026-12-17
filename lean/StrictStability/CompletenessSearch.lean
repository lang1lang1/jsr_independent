module

public import StrictStability.CompletenessArithmetic

@[expose] public section

/-! Primitive recursive enumeration of the products and their absolute row sums. -/

namespace StrictStability.Certificate

abbrev Mat (d : ℕ) := Fin d → Fin d → Q

variable {d : ℕ}

def ident (d : ℕ) : Mat d := fun i j => encodeQ (if i = j then 1 else 0)

def mul (U V : Mat d) : Mat d := fun i j => sumQ fun k => mulQ (U i k) (V k j)

def row (U : Mat d) (i : Fin d) := sumQ fun j => absQ (U i j)

noncomputable def realM (U : Mat d) : Square d ℝ := Matrix.of fun i j => val (U i j)

@[simp] theorem realM_ident : realM (ident d) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [realM, ident, val_encodeQ, Matrix.one_apply, h]

@[simp] theorem realM_mul (U V : Mat d) : realM (mul U V) = realM U * realM V := by
  ext i j
  simp [realM, mul, Matrix.mul_apply]

@[simp] theorem val_row (U : Mat d) (i : Fin d) : val (row U i) = rowSum (realM U) i := by
  simp [row, rowSum, realM]

theorem pr_mulM : Primrec₂ (@mul d) := by
  apply pr_fin
  intro i
  apply pr_fin
  intro j
  apply pr_sum
  intro k
  exact pr_mul (Primrec.fin_app.comp (Primrec.fin_app.comp .fst (.const i)) (.const k))
    (Primrec.fin_app.comp (Primrec.fin_app.comp .snd (.const k)) (.const j))

theorem pr_row (i : Fin d) : Primrec fun U : Mat d => row U i := by
  apply pr_sum
  intro j
  exact pr_abs (Primrec.fin_app.comp (Primrec.fin_app.comp .id (.const i)) (.const j))

def Good (U : Mat d) : Prop := ∀ i, val (row U i) < 1

theorem pr_good : PrimrecPred (@Good d) := by
  have h : ∀ s : Finset (Fin d), PrimrecPred (fun U : Mat d => ∀ i ∈ s, val (row U i) < 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (Primrec.eq.comp (Primrec.const (0 : ℕ)) (.const 0)).of_eq fun U => by simp
    | @insert i s _ ih =>
      exact ((pr_lt (pr_row i) (.const (encodeQ 1))).and ih).of_eq fun U => by simp [val_encodeQ]
  exact (h Finset.univ).of_eq fun U => by simp [Good]

variable (X Y : Fin 2 → Square d ℚ)

def letter (x : Dyadic) (l : Fin 2) : Mat d := fun i j =>
  addQ (encodeQ (X l i j)) (mulQ (dyadicQ x) (encodeQ (Y l i j)))

noncomputable def family (x : Dyadic) (l : Fin 2) : Square d ℝ :=
  (pencil X Y (dyadicValue x) l).map (fun q => (q : ℝ))

@[simp] theorem realM_letter (x : Dyadic) (l : Fin 2) :
    realM (letter X Y x l) = family X Y x l := by
  ext i j
  simp [realM, letter, val_encodeQ, family, pencil]

theorem pr_letter (l : Fin 2) : Primrec fun x => letter X Y x l := by
  exact pr_fin fun i => pr_fin fun j => pr_add (.const _) (pr_mul pr_dyadic (.const _))

def extend (x : Dyadic) (L : List (Mat d)) : List (Mat d) :=
  L.flatMap fun U => List.ofFn fun l => mul U (letter X Y x l)

set_option maxHeartbeats 1200000 in
theorem pr_extend : Primrec₂ (extend X Y) := by
  unfold Primrec₂ extend
  refine Primrec.list_flatMap (α := Dyadic × List (Mat d)) (β := Mat d) (σ := Mat d)
    (g := fun p U => List.ofFn fun l => mul U (letter X Y p.1 l)) .snd ?_
  exact Primrec.list_ofFn (f := fun (l : Fin 2) (p : (Dyadic × List (Mat d)) × Mat d) => mul p.2 (letter X Y p.1.1 l))
    fun l => pr_mulM.comp .snd ((pr_letter X Y l).comp (Primrec.fst.comp .fst))

def products (x : Dyadic) (n : ℕ) := (extend X Y x)^[n] [ident d]

set_option maxHeartbeats 1200000 in
theorem pr_products : Primrec₂ (products X Y) :=
  Primrec.nat_iterate (α := Dyadic × ℕ) (β := List (Mat d)) (h := fun p L => extend X Y p.1 L) .snd (.const [ident d])
    ((pr_extend X Y).comp (Primrec.fst.comp .fst) .snd)

/-- Membership after decoding is exactly membership in the set of products of length `n`. -/
theorem products_spec (x : Dyadic) (n : ℕ) (M : Square d ℝ) :
    (∃ U ∈ products X Y x n, realM U = M) ↔
      ∃ w : List (Fin 2), w.length = n ∧ wordProd (family X Y x) w = M := by
  induction n generalizing M with
  | zero => simp [products, wordProd]
  | succ n ih =>
    have he : products X Y x (n+1) = extend X Y x (products X Y x n) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    simp only [extend, List.mem_flatMap, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨U, hU, l, rfl⟩, rfl⟩
      obtain ⟨w, hw, hw'⟩ := (ih _).mp ⟨U, hU, rfl⟩
      refine ⟨l :: w, by simp [hw], ?_⟩
      rw [show l :: w = [l] ++ w by rfl, wordProd_append, hw']
      simp [wordProd]
    · rintro ⟨(_|⟨l,w⟩), hw, rfl⟩
      · simp at hw
      simp only [List.length_cons, Nat.succ.injEq] at hw
      obtain ⟨U, hU, hU'⟩ := (ih _).mpr ⟨w, hw, rfl⟩
      refine ⟨_, ⟨U, hU, l, rfl⟩, ?_⟩
      rw [show l :: w = [l] ++ w by rfl, wordProd_append, realM_mul, hU']
      simp [wordProd]

def Check (x : Dyadic) (n : ℕ) : Prop := 0 < n ∧ ∀ U ∈ products X Y x n, Good U

theorem pr_check : PrimrecRel (Check X Y) :=
  (Primrec.nat_lt.comp (.const 0) .snd).and (pr_good.forall_mem_list.comp (pr_products X Y))

theorem check_iff [NeZero d] (x : Dyadic) :
    (∃ n, Check X Y x n) ↔ radius (pencil X Y (dyadicValue x)) < 1 := by
  change _ ↔ jsr (family X Y x) < 1
  rw [jsr_lt_one_iff_rowSum]
  apply exists_congr
  intro n
  unfold Check
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h w hw i
    obtain ⟨U, hU, hU'⟩ := (products_spec X Y x n _).mpr ⟨w, hw, rfl⟩
    rw [← hU', ← val_row]
    exact h U hU i
  · intro h U hU i
    obtain ⟨w, hw, hw'⟩ := (products_spec X Y x n _).mp ⟨U, hU, rfl⟩
    rw [val_row, ← hw']
    exact h w hw i

end StrictStability.Certificate


