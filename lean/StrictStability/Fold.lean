module

public import StrictStability.FoldCoefficients
public import StrictStability.FoldPeriod

@[expose] public section

/-! Transferring interval estimates to the paperfolding hierarchy. -/

noncomputable section
namespace StrictStability.Fold

/-- The good-window predicate depends only on its eight signs. -/
theorem good_of_block {x y : Signs} {a b : ℤ} (he : block x a 8 = block y b 8)
    (hg : Good x a) : Good y b := by
  have hh (i : ℤ) (hl : a ≤ i) (hu : i < a+6) : hit x i ↔ hit y (i-a+b) := by
    have h (j : ℤ) (hj : a ≤ j) (hj' : j < a+8) : x j = y (j-a+b) := by
      have h₀ := block_eq_iff.mp he (j-a).toNat (by omega)
      rwa [show a+((j-a).toNat : ℤ) = j by omega, show b+((j-a).toNat : ℤ) = j-a+b by omega] at h₀
    rw [hit, hit, h i hl (by omega), h (i+2) (by omega) (by omega),
      show i+2-a+b = i-a+b+2 by omega]
  obtain ⟨i, j, hi, hi', hj, hj', hu, hv, heq, hp⟩ := hg
  refine ⟨i-a+b, j-a+b, by omega, by omega, by omega, by omega,
    (hh i hi hi').mp hu, mt (hh j hj hj').mpr hv, by omega, ?_⟩
  intro k hk hk' hhit
  have h := (hh (k-b+a) (by omega) (by omega)).mpr (by rwa [show k-b+a-a+b = k by omega])
  have hd := hp _ (by omega) (by omega) h
  omega

/-- A loss of at least `ε` per interior bad window, up to a common end correction. -/
def LossEstimate (B : Signs → ℤ → ℕ → ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ ∀ (x : Signs) (i : ℤ) (n : ℕ) (F : Finset ℤ),
    (∀ j ∈ F, i < j ∧ j+7 ≤ i+n ∧ ¬Good x j) →
    Real.log (B x i n) + ε * F.card ≤ C

def Lower (B : Signs → ℤ → ℕ → ℝ) (x : Signs) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i n, c ≤ B x i n

theorem good_of_loss {B : Signs → ℤ → ℕ → ℝ} (h : LossEstimate B) {x : Signs}
    (hr : Repeats x) (hl : Lower B x) : ∀ a, Good x a := by
  obtain ⟨ε, C, hε, hb⟩ := h
  obtain ⟨c, hc, hl⟩ := hl
  intro a
  by_contra hbad
  have hinf : {j : ℤ | ¬Good x j}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro i
    obtain ⟨k, hk, he⟩ := hr a 8 (i+1)
    exact ⟨k, fun hgood => hbad (good_of_block he hgood), by omega⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((C-Real.log c)/ε)
  obtain ⟨F, hF, hcard⟩ := hinf.exists_subset_card_eq m
  obtain ⟨a, ha⟩ := F.finite_toSet.bddBelow
  obtain ⟨b, hbb⟩ := F.finite_toSet.bddAbove
  have h₁ := hb x (a-1) (b+8-a).toNat F (by
    intro j hj
    have hleft : a ≤ j := ha hj
    have hright : j ≤ b := hbb hj
    exact ⟨by omega, by omega, hF hj⟩)
  rw [hcard] at h₁
  have h₂ := Real.log_le_log hc (hl (a-1) (b+8-a).toNat)
  linarith [(div_lt_iff₀ hε).mp hm]

variable {K : Type*} [NormedField K]

def sign (b : Bool) : K := if b then 1 else -1

def letters (x : Signs) (a : ℤ) (i : ℕ) : K := sign (x (a+i))

def read (f : Form K) (s : K) (x : Signs) (a : ℤ) (n : ℕ) : K :=
  entry (f.kernel s) (letters x a) n

theorem read_decimate (f : Form K) (s : K) {x : Signs} {r : ℤ} (ha : Alternates x r)
    (a : ℤ) (n : ℕ) :
    read f s x (r+2*a) (2*n+1) = read f.bar (s^2) (retained x r) a n := by
  let e : K := sign (x (r+2*a+1))
  have he : e^2 = 1 := by unfold e sign; split <;> simp
  refine f.decimate s he ?_ ?_ n
  · intro i
    induction i with
    | zero => simp [letters, e]
    | succ i ih =>
      have h₁ := ha (a+i)
      have h₂ : letters x (r+2*a) (2*(i+1)+1) = -(letters x (r+2*a) (2*i+1) : K) := by
        unfold letters
        rw [show r+2*a+((2*(i+1)+1 : ℕ) : ℤ) = r+2*(a+i)+1+2 by omega,
          show r+2*a+((2*i+1 : ℕ) : ℤ) = r+2*(a+i)+1 by omega]
        have hh : ∀ b c : Bool, b ≠ c → sign c = -(sign b : K) := by
          intro b c h
          cases b <;> cases c <;> simp_all [sign]
        exact hh _ _ h₁
      rw [h₂, ih, pow_succ]
      ring
  · intro i
    unfold letters retained
    rw [show r+2*a+((2*i : ℕ) : ℤ) = r+2*(a+i) by omega]

def weight (f : Form K) (s : K) (a : ℕ) (x : Signs) (i : ℤ) (n : ℕ) : ℝ :=
  ‖read .basic s x i n‖^a * ‖read f s x i n‖^2

theorem weight_decimate (f : Form K) (s : K) (a : ℕ) {x : Signs} {r : ℤ}
    (ha : Alternates x r) (i : ℤ) (n : ℕ) :
    weight f s a x (r+2*i) (2*n+1) = weight f.bar (s^2) a (retained x r) i n := by
  rw [weight, read_decimate _ _ ha, read_decimate _ _ ha]
  rfl

theorem paperfolding_of_loss (a : ℕ) (f : Form K) (s : K)
    (h : ∀ j : ℕ, LossEstimate (weight (Form.bar^[j] f) (s^(2^j : ℕ)) a))
    {x : Signs} (hr : Repeats x) (hl : Lower (weight f s a) x) : Paperfolding x := by
  let P : Signs → Prop := fun y => Repeats y ∧
    ∃ j : ℕ, Lower (weight (Form.bar^[j] f) (s^(2^j : ℕ)) a) y
  refine paperfolding_of_descent P ?_ ⟨hr, 0, by simpa using hl⟩
  rintro y ⟨hy, j, hj⟩
  have hg := good_of_loss (h j) hy hj
  obtain ⟨r, hr', ha⟩ := alternating_half hg
  obtain ⟨c, hc, hb⟩ := hj
  refine ⟨r, hr', ha, retained_repeats hg hy r, j+1, c, hc, fun i n => ?_⟩
  rw [Function.iterate_succ_apply', pow_succ 2 j, pow_mul, ← weight_decimate _ _ _ ha]
  exact hb _ _



open PowerSeries

@[simp] theorem read_zero (f : Form K) (s : K) (x : Signs) (i : ℤ) : read f s x i 0 = 1 := by
  have h := (solves_iff (f.kernel_constant s)).mp
    (signedSeries_solves (f.kernel_constant s) (letters x i)) 0
  simp only [read, entry, prefixSign, Finset.range_zero, Finset.prod_empty, one_mul]
  simpa using h

@[simp] theorem read_one (f : Form K) (s : K) (x : Signs) (i : ℤ) : read f s x i 1 = 1 := by
  have h := (solves_iff (f.kernel_constant s)).mp
    (signedSeries_solves (f.kernel_constant s) (letters x i))
  have h₀ := h 0
  simp at h₀
  have h₁ := h 1
  have hn : coeff 1 (double (f.kernel s)) = 0 := coeff_expand_of_not_dvd _ _ _ (by decide)
  simp only [read, entry, prefixSign, Finset.range_one, Finset.prod_singleton]
  rw [h₁, rhs_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, hn, mul_zero,
    sub_zero, coeff_zero_eq_constantCoeff, h₀]
  unfold letters sign
  split <;> simp

def logEntry (f : Form K) (s : K) (x : Signs) (i : ℤ) (n : ℕ) := Real.log ‖read f s x i n‖

/-- Uniform one-letter estimates for both ends of an interval. -/
structure EndEstimate (f : Form K) (s : K) : Prop where
  nonzero : ∀ x i n, read f s x i n ≠ 0
  right : ∀ x i n, |logEntry f s x i (n+1) - logEntry f s x i n| ≤ 512 * ‖s‖
  left : ∀ x i n, |logEntry f s x i (n+1) - logEntry f s x (i+1) n| ≤ 512 * ‖s‖

theorem EndEstimate.trim {f : Form K} {s : K} (h : EndEstimate f s) (x : Signs) (i : ℤ)
    (n l r : ℕ) (hl : l ≤ 1) (hr : r ≤ 1) :
    |logEntry f s x i (n+l+r)| ≤ |logEntry f s x (i+l) n| + 1024 * ‖s‖ := by
  have h₁ : |logEntry f s x i (n+l+r) - logEntry f s x i (n+l)| ≤ 512 * ‖s‖ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · simp
    · exact h.right _ _ _
  have h₂ : |logEntry f s x i (n+l) - logEntry f s x (i+l) n| ≤ 512 * ‖s‖ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
    · simp
    · simpa using h.left x i n
  have ht (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
  linarith [ht (logEntry f s x i (n+l+r)) (logEntry f s x i (n+l)),
    ht (logEntry f s x i (n+l)) (logEntry f s x (i+l) n)]

/-- Removing at most one sign at either end and squaring the parameter bounds the
loss at every level by a geometric series, uniformly in the initial position. -/
theorem logEntry_bound (f : Form K) (s : K) (hs : ‖s‖ ≤ 1/2)
    (h : ∀ j : ℕ, EndEstimate (Form.bar^[j] f) (s^(2^j : ℕ)))
    {x : Signs} (hp : Paperfolding x) (i : ℤ) (n : ℕ) :
    |logEntry f s x i n| ≤ 2048 * ‖s‖ := by
  induction n using Nat.strong_induction_on generalizing f s x i with
  | h n ih =>
    by_cases hn : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;>
        simp [logEntry]
    obtain ⟨r, _, ha, hcoarse⟩ := hp.peel
    let b := (i-r+1)/2
    let l := (r+2*b-i).toNat
    let m := (n-l-1)/2
    let t := n-l-(2*m+1)
    have hl : l ≤ 1 := by unfold l b; omega
    have hi : i+l = r+2*b := by unfold l b; omega
    have ht : t ≤ 1 := by unfold t m; omega
    have hn' : n = 2*m+1+l+t := by unfold t m; omega
    have hsm : m < n := by omega
    have hsq : ‖s^2‖ ≤ ‖s‖/2 := by rw [norm_pow]; nlinarith [norm_nonneg s]
    have hc (j : ℕ) : EndEstimate (Form.bar^[j] f.bar) ((s^2)^(2^j : ℕ)) := by
      rw [← Function.iterate_succ_apply, ← pow_mul, ← pow_succ']
      exact h (j+1)
    have hnext := ih m hsm f.bar (s^2) (by linarith [norm_nonneg s]) hc hcoarse b
    have h₀ : EndEstimate f s := by simpa using h 0
    have htrim := h₀.trim x i (2*m+1) l t hl ht
    rw [← hn', hi] at htrim
    have he : logEntry f s x (r+2*b) (2*m+1) =
        logEntry f.bar (s^2) (retained x r) b m := by rw [logEntry, logEntry, read_decimate _ _ ha]
    rw [he] at htrim
    linarith

theorem read_lower (f : Form K) (s : K) (hs : ‖s‖ ≤ 1/2)
    (h : ∀ j : ℕ, EndEstimate (Form.bar^[j] f) (s^(2^j : ℕ)))
    {x : Signs} (hp : Paperfolding x) (i : ℤ) (n : ℕ) :
    Real.exp (-(2048 * ‖s‖)) ≤ ‖read f s x i n‖ := by
  have h₀ : EndEstimate f s := by simpa using h 0
  have hl := (abs_le.mp (logEntry_bound f s hs h hp i n)).1
  have he := Real.exp_le_exp.mpr hl
  rwa [logEntry, Real.exp_log (norm_pos_iff.mpr (h₀.nonzero _ _ _))] at he

theorem lower_of_paperfolding (a : ℕ) (f : Form K) (s : K) (hs : ‖s‖ ≤ 1/2)
    (hA : ∀ j : ℕ, EndEstimate (Form.bar^[j] .basic) (s^(2^j : ℕ)))
    (hG : ∀ j : ℕ, EndEstimate (Form.bar^[j] f) (s^(2^j : ℕ)))
    {x : Signs} (hp : Paperfolding x) : Lower (weight f s a) x := by
  refine ⟨Real.exp (-(2048 * ‖s‖))^a * Real.exp (-(2048 * ‖s‖))^2, by positivity,
    fun i n => ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (read_lower .basic s hs hA hp i n) a)
    (pow_le_pow_left₀ (by positivity) (read_lower f s hs hG hp i n) 2) (by positivity) (by positivity)






@[simp] theorem norm_letters (x : Signs) (i : ℤ) (j : ℕ) : ‖(letters x i j : K)‖ = 1 := by
  unfold letters sign
  split <;> simp

theorem sq_letters (x : Signs) (i : ℤ) (j : ℕ) : (letters x i j : K)^2 = 1 := by
  unfold letters sign
  split <;> simp

theorem read_reverse (f : Form K) (r : K) (x : Signs) (i : ℤ) (n : ℕ) :
    read f (r^2) x i n = read f (r^2) (fun k => x (i+n+1-k)) 0 n := by
  apply Companion.reverse_entry _ _ (sq_letters _ _) (sq_letters _ _)
  rw [reverse_range]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  unfold letters
  congr 2
  omega

theorem endEstimate_of_coeff (f : Form K) (r : K) (hr : ‖r^2‖ ≤ 1/256)
    (h : ∀ j : ℕ, ‖coeff j (f.kernel (r^2))‖ ≤ (16*‖r^2‖)^j) : EndEstimate f (r^2) := by
  have step (x : Signs) (i : ℤ) (n : ℕ) :=
    entry_ratio (norm_nonneg _) hr (f.kernel_constant _) h (norm_letters x i) n
  refine ⟨fun x i n => (step x i n).1, fun x i n => (step x i n).2, ?_⟩
  intro x i n
  rw [logEntry, logEntry, read_reverse f r x i (n+1), read_reverse f r x (i+1) n,
    show i+(↑(n+1) : ℤ)+1 = i+1+n+1 by omega]
  exact (step _ 0 n).2



theorem all_scales (f : Form K) (r : K) (hr : ‖r^2‖ ≤ 1/256) (j : ℕ) :
    EndEstimate (Form.bar^[j] f) ((r^2)^(2^j : ℕ)) := by
  have h : ‖(r^2)^(2^j : ℕ)‖ ≤ 1/256 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (by linarith : ‖r^2‖ ≤ 1) (by positivity : (2:ℕ)^j ≠ 0)).trans hr
  rw [show (r^2)^(2^j : ℕ) = (r^(2^j : ℕ))^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]] at h ⊢
  exact endEstimate_of_coeff _ _ h (Form.coeff_kernel _ h)

theorem uniform_lower (a : ℕ) (f : Form K) (r : K) (hr : ‖r^2‖ ≤ 1/256)
    {x : Signs} (hp : Paperfolding x) (i : ℤ) (n : ℕ) :
    Real.exp (-(2048 * ‖r^2‖))^a * Real.exp (-(2048 * ‖r^2‖))^2 ≤ weight f (r^2) a x i n := by
  have hs : ‖r^2‖ ≤ 1/2 := by linarith
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (read_lower .basic _ hs (all_scales _ r hr) hp i n) a)
    (pow_le_pow_left₀ (by positivity) (read_lower f _ hs (all_scales _ r hr) hp i n) 2)
    (by positivity) (by positivity)

/-- The logarithmic bound for the actual matrix entry at the parameters in the paper. -/
theorem matrix_log_bound (f : Form K) (r : K) (hr : ‖r^2‖ ≤ 1/2^200)
    {x : Signs} (hp : Paperfolding x) (i : ℤ) (n : ℕ) :
    |Real.log ‖f.Tprod r (letters x i) n 0 0‖| < 1/100 := by
  rw [Form.Tprod_entry _ _ (sq_letters x i)]
  have h := logEntry_bound f (r^2) (by linarith) (all_scales f r (by linarith)) hp i n
  exact h.trans_lt (by linarith)

theorem weight_iff_paperfolding (a : ℕ) (f : Form K) (r : K) (hr : ‖r^2‖ ≤ 1/256)
    (h : ∀ j : ℕ, LossEstimate (weight (Form.bar^[j] f) ((r^2)^(2^j : ℕ)) a))
    (x : Signs) : Repeats x ∧ Lower (weight f (r^2) a) x ↔ Paperfolding x := by
  constructor
  · exact fun ⟨hr', hl⟩ => paperfolding_of_loss a f _ h hr' hl
  · intro hp
    exact ⟨hp.uniformlyRecurrent.recurrent, _, by positivity, uniform_lower a f r hr hp⟩

end StrictStability.Fold
