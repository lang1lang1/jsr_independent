module

public import StrictStability.Schur

@[expose] public section

/-! A nondecaying power gives a two-sided periodic extremal word. -/

open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

def periodicWord (w : List α) (hw : w ≠ []) (i : ℤ) : α :=
  w[(i % (w.length : ℤ)).toNat]'(by
    have h := List.length_pos_iff.mpr hw
    have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < w.length)
    omega)

theorem periodicWord_period (w : List α) (hw : w ≠ []) :
    Function.Periodic (periodicWord w hw) (w.length : ℤ) := by
  intro i
  simp [periodicWord, Int.add_emod_right]

theorem periodicWord_block (w : List α) (hw : w ≠ []) :
    block (periodicWord w hw) 0 w.length = w := by
  conv => rhs; rw [← List.ofFn_get w]
  unfold block
  congr 1
  funext i
  have he : (i.val : ℤ) % (w.length : ℤ) = i.val := Int.emod_eq_of_lt (by omega) (by omega)
  simp [periodicWord, he]

theorem periodic_block {x : ℤ → α} {p : ℤ} (hp : Function.Periodic x p) (i a : ℤ) (n : ℕ) :
    block x (i + a * p) n = block x i n := by
  unfold block
  congr 1
  funext j
  rw [add_right_comm, show a*p = a • p by simp]
  exact hp.zsmul a _

theorem recurrent_of_periodic {x : ℤ → α} {p : ℕ} (hp : 0 < p) (hx : Function.Periodic x (p : ℤ)) :
    UniformlyRecurrent x := by
  intro i n
  refine ⟨p, fun j => ?_⟩
  have hl := Int.emod_nonneg (i-j) (by omega : (p : ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos (i-j) (by omega : (0 : ℤ) < p)
  refine ⟨j + (i-j) % p, by omega, by omega, ?_⟩
  rw [show j + (i-j) % p = i + (-((i-j)/p)) * p by
    rw [neg_mul, mul_comm]; have := Int.emod_add_mul_ediv (i-j) p; omega]
  exact periodic_block hx _ _ _

theorem periodicWord_repeat (w : List α) (hw : w ≠ []) (m : ℕ) :
    block (periodicWord w hw) 0 (m*w.length) = repeatWord w m := by
  induction m with
  | zero => simp [repeatWord, block]
  | succ m ih =>
    rw [Nat.succ_mul, block_add, ih, repeatWord_add, Nat.cast_mul,
      periodic_block (periodicWord_period w hw), periodicWord_block]
    simp [repeatWord]

variable (A : α → Matrix ι ι ℝ) {D : ℝ}

theorem periodic_extremal (hd : 0 < D) (hb : ProductBound A D) (w : List α) (hw : w ≠ [])
    (h : ¬ PowerDecay (wordProd A w)) :
    UniformlyRecurrent (periodicWord w hw) ∧ Extremal A (periodicWord w hw) := by
  have hw' := List.length_pos_iff.mpr hw
  have hp := periodicWord_period w hw
  refine ⟨recurrent_of_periodic hw' hp, ?_⟩
  rw [PowerDecay, NormedAddGroup.tendsto_nhds_zero] at h
  push Not at h
  obtain ⟨ε, hε, he⟩ := h
  refine ⟨ε / D ^ 2, by positivity, fun i n => ?_⟩
  let a := (i % (w.length : ℤ)).toNat
  have ha : (a : ℤ) = i % (w.length : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hi : i = (a : ℤ) + (i / (w.length : ℤ)) * w.length := by
    rw [ha, mul_comm, Int.emod_add_mul_ediv]
  obtain ⟨m, hm, hm'⟩ := frequently_atTop.mp he (a+n)
  have hm'' : a+n ≤ m*w.length := hm.trans (Nat.le_mul_of_pos_right _ hw')
  let x := periodicWord w hw
  rw [hi, periodic_block hp]
  apply factor_lower A hd hb (block x 0 a) _ (block x (0 + (a+n : ℕ)) (m*w.length-(a+n)))
  have heq : block x 0 (m*w.length) = block x 0 a ++ block x a n ++
      block x (0 + (a+n : ℕ)) (m*w.length-(a+n)) := by
    conv => lhs; rw [← Nat.add_sub_of_le hm'', block_add, block_add]
    simp
  rw [← heq, periodicWord_repeat, repeatWord_prod]
  exact hm'

theorem allDecay_of_no_periodic (hd : 0 < D) (hb : ProductBound A D)
    (h : ∀ x : ℤ → α, UniformlyRecurrent x → Extremal A x → ∀ p : ℕ, 0 < p →
      ¬ Function.Periodic x (p : ℤ)) : AllDecay A := by
  intro w hw
  by_contra hn
  obtain ⟨hu, he⟩ := periodic_extremal A hd hb w hw hn
  exact h _ hu he _ (List.length_pos_iff.mpr hw) (periodicWord_period w hw)

end StrictStability


