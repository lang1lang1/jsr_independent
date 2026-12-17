module

public import StrictStability.Weighted

@[expose] public section

/-! A finite row-sum certificate for strict stability, with Euclidean operator norms. -/

open Filter Matrix Finset
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
namespace StrictStability

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

def rowSum (A : Matrix ι ι ℝ) (i : ι) := ∑ j, |A i j|

omit [DecidableEq ι] in
theorem rowSum_nonneg (A : Matrix ι ι ℝ) (i : ι) : 0 ≤ rowSum A i :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem rowSum_bound (A : Matrix ι ι ℝ) (i : ι) : rowSum A i ≤ Fintype.card ι * ‖A‖ := by
  calc
    _ ≤ ∑ _j : ι, ‖A‖ := sum_le_sum fun j _ => by simpa using entry_norm_le A i j
    _ = _ := by simp

omit [DecidableEq ι] in
theorem rowSum_mul {A B : Matrix ι ι ℝ} {b : ℝ} (hb : ∀ i, rowSum B i ≤ b) (i : ι) :
    rowSum (A * B) i ≤ rowSum A i * b := by
  unfold rowSum at *
  simp only [mul_apply]
  calc
    _ ≤ ∑ j, ∑ k, |A i k * B k j| := sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = ∑ k, |A i k| * ∑ j, |B k j| := by rw [sum_comm]; simp [abs_mul, mul_sum]
    _ ≤ _ := by rw [sum_mul]; exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)

theorem norm_le_rowSum {A : Matrix ι ι ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, rowSum A i ≤ b) :
    ‖A‖ ≤ Fintype.card ι * b := by
  refine opNorm_le_card _ hb fun i j => le_trans ?_ (h i)
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _) (mem_univ _)

variable (A : α → Matrix ι ι ℝ)

private theorem rowSum_blocks {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : List α, w.length = n → ∀ i, rowSum (wordProd A w) i ≤ r)
    (k : ℕ) (w : List α) (hw : w.length = n*k) (i : ι) : rowSum (wordProd A w) i ≤ r^k := by
  induction k generalizing w i with
  | zero =>
    have hw' : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    simp [hw', rowSum, Matrix.one_apply, apply_ite abs]
  | succ k ih =>
    rw [Nat.mul_succ] at hw
    rw [← List.take_append_drop n w, wordProd_append, pow_succ]
    exact (rowSum_mul (h (w.take n) (by simp [hw])) i).trans
      (mul_le_mul_of_nonneg_right (ih _ (by simp [hw]) i) hr)

variable [Fintype α] [Nonempty α] [Nonempty ι]

/-- The search may stop as soon as every row of every word of one length sums to less than one. -/
theorem jsr_lt_one_iff_rowSum : jsr A < 1 ↔
    ∃ n : ℕ, 0 < n ∧ ∀ w : List α, w.length = n → ∀ i, rowSum (wordProd A w) i < 1 := by
  constructor
  · intro hs
    have h := (maxNorm_tendsto_zero A hs).const_mul (Fintype.card ι : ℝ)
    rw [mul_zero] at h
    obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (h.eventually_lt_const zero_lt_one)).exists
    refine ⟨n, hn, fun w hw i => (rowSum_bound _ _).trans_lt ?_⟩
    have hw' := le_maxNorm A w
    rw [hw] at hw'
    exact (mul_le_mul_of_nonneg_left hw' (by positivity)).trans_lt hlt
  · rintro ⟨n, hn, h⟩
    let f : (Fin n → α) × ι → ℝ := fun p => rowSum (wordProd A (List.ofFn p.1)) p.2
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hr : 0 ≤ f p := rowSum_nonneg _ _
    have hr' : f p < 1 := h _ List.length_ofFn _
    have hbound : ∀ w : List α, w.length = n → ∀ i, rowSum (wordProd A w) i ≤ f p := by
      intro w hw i
      subst n
      simpa [f] using hp (w.get, i) (Finset.mem_univ _)
    have hdec := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (Fintype.card ι : ℝ)
    rw [mul_zero] at hdec
    obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (hdec.eventually_lt_const zero_lt_one)).exists
    obtain ⟨w, hw, hw'⟩ := maxNorm_attained A (n*k)
    apply (jsr_lt_one_iff A).mpr
    refine ⟨n*k, Nat.mul_pos hn hk, ?_⟩
    rw [hw']
    exact (norm_le_rowSum (pow_nonneg hr _) (rowSum_blocks A hr hbound k w hw)).trans_lt hk'

end StrictStability

