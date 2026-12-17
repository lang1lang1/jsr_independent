module

public import StrictStability.Assembly

@[expose] public section

/-! A single sign change preserves both extremal lower bounds. -/

noncomputable section
namespace StrictStability.Fold
open Loss

def flipAt (x : Signs) (i : ℤ) : Signs := fun j => if j = i then !(x j) else x j

private theorem log_cut (f : Form ℂ) {s : ℂ} (hs : ‖s‖ ≤ 1/4096) (x : Signs)
    (a : ℤ) (k m : ℕ) :
    |logEntry f s x a (k+m) - (logEntry f s x a k + logEntry f s x (a+k) m)| ≤ 1 := by
  have h := (Complex.abs_re_le_norm _).trans (log_cut_bound f x a k m hs)
  have hn (a : ℤ) (n : ℕ) : ‖signedValue f x a n s‖ ≠ 0 := norm_ne_zero_iff.mpr (signedValue_ne _ _ _ _ hs)
  rw [Complex.log_re,cutQuot,norm_div,norm_mul,Real.log_div (hn _ _) (mul_ne_zero (hn _ _) (hn _ _)),
    Real.log_mul (hn _ _) (hn _ _)] at h
  simpa only [logEntry,norm_read_eq] using h

private theorem outside_flip (f : Form ℂ) (r : ℂ) (x : Signs) (i a : ℤ) (n : ℕ)
    (hi : i ≤ a ∨ a+n < i) : logEntry f (r^2) (flipAt x i) a n = logEntry f (r^2) x a n := by
  have hprod : f.Tprod r (letters (flipAt x i) a) n = f.Tprod r (letters x a) n := by
    unfold Form.Tprod
    congr 2
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    unfold letters flipAt
    rw [ite_eq_right (by omega)]
  rw [logEntry,logEntry,read,read,← Form.Tprod_entry _ _ (sq_letters _ _),
    ← Form.Tprod_entry _ _ (sq_letters _ _),hprod]

theorem log_flip (f : Form ℂ) {r : ℂ} (hr : ‖r^2‖ ≤ 1/4096) (x : Signs) (i a : ℤ) (n : ℕ) :
    |logEntry f (r^2) (flipAt x i) a n - logEntry f (r^2) x a n| ≤ 4 := by
  by_cases hi : i ≤ a ∨ a+n < i
  · simp [outside_flip f r x i a n hi]
  let k := (i-a-1).toNat
  let m := n-k-1
  have he : a+(k:ℤ)+1 = i := by unfold k; omega
  have hn : n = k+(1+m) := by unfold m; omega
  have split (y : Signs) :
      |logEntry f (r^2) y a n - (logEntry f (r^2) y a k + logEntry f (r^2) y i m)| ≤ 2 := by
    have h₁ := log_cut f hr y a k (1+m)
    have h₂ := log_cut f hr y (a+k) 1 m
    rw [← hn,abs_le] at h₁
    rw [Nat.cast_one,he,show logEntry f (r^2) y (a+k) 1 = 0 by simp [logEntry],abs_le] at h₂
    rw [abs_le]; constructor <;> linarith
  have h := split (flipAt x i)
  rw [outside_flip f r x i a k (by omega),outside_flip f r x i i m (by omega),abs_le] at h
  rw [abs_le]; constructor <;> linarith [abs_le.mp (split x)]

theorem log_weight_flip (f : Form ℂ) (p : ℕ) {r : ℂ} (hr : ‖r^2‖ ≤ 1/4096)
    (x : Signs) (i a : ℤ) (n : ℕ) :
    |Real.log (weight f (r^2) p (flipAt x i) a n) - Real.log (weight f (r^2) p x a n)| ≤ 4*p+8 := by
  have he (y : Signs) : Real.log (weight f (r^2) p y a n) =
      p * logEntry .basic (r^2) y a n + 2 * logEntry f (r^2) y a n := by
    have hn (g : Form ℂ) : ‖read g (r^2) y a n‖ ≠ 0 := by
      rw [norm_read_eq]; exact norm_ne_zero_iff.mpr (signedValue_ne _ _ _ _ hr)
    rw [weight,Real.log_mul (pow_ne_zero _ (hn _)) (pow_ne_zero _ (hn _)),Real.log_pow,Real.log_pow]
    norm_num [logEntry]
  rw [he,he,abs_le]
  have h₁ := abs_le.mp (log_flip .basic hr x i a n)
  have h₂ := abs_le.mp (log_flip f hr x i a n)
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁.1 (Nat.cast_nonneg (α := ℝ) p),
    mul_le_mul_of_nonneg_left h₁.2 (Nat.cast_nonneg (α := ℝ) p)]

theorem Lower.flip {f : Form ℂ} {p : ℕ} {r : ℂ} (hr : ‖r^2‖ ≤ 1/4096)
    {x : Signs} (h : Lower (weight f (r^2) p) x) (i : ℤ) : Lower (weight f (r^2) p) (flipAt x i) := by
  obtain ⟨c,hc,hc'⟩ := h
  refine ⟨Real.exp (Real.log c - (4*p+8)),Real.exp_pos _,fun a n => ?_⟩
  have hn (g : Form ℂ) : 0 < ‖read g (r^2) (flipAt x i) a n‖ := by
    rw [norm_read_eq]; exact norm_pos_iff.mpr (signedValue_ne _ _ _ _ hr)
  have hw : 0 < weight f (r^2) p (flipAt x i) a n :=
    mul_pos (pow_pos (hn _) p) (pow_pos (hn _) 2)
  rw [← Real.le_log_iff_exp_le hw]
  linarith [(abs_le.mp (log_weight_flip f p hr x i a n)).1,Real.log_le_log hc (hc' a n)]

theorem flip_not_paperfolding {x : Signs} (hx : Paperfolding x) {r : ℤ} (hr : Alternates x r) (j : ℤ) :
    ¬Paperfolding (flipAt x (r+2*j+1)) := by
  let i := r+2*j+1
  have hi : hit (flipAt x i) i := by
    have hn : x i ≠ x (i+2) := hr j
    simp only [hit,flipAt,ite_true,ite_eq_right (show i+2 ≠ i by omega)]
    exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ hn
  obtain ⟨u,v,hu,_,_,_,hu',_⟩ := hx.good (i+1)
  have hfu : hit (flipAt x i) u := by
    simp only [hit,flipAt,ite_eq_right (show u ≠ i by omega),ite_eq_right (show u+2 ≠ i by omega)]
    exact hu'
  intro hp
  have he := hit_parity hp.good hi hfu
  apply hr ((u-r)/2)
  rwa [show r+2*((u-r)/2)+1 = u by unfold i at he; omega]

/-- Any one-site change preserves extremality for each of the two matrix pairs. -/
theorem flip_extremal (k : ℕ) (hk : 100 ≤ k) {x : Signs} (i : ℤ) :
    (Extremal (Signed.realPair (Signed.parameter k)) x →
      Extremal (Signed.realPair (Signed.parameter k)) (flipAt x i)) ∧
    (Extremal (Positive.pair (1/2^k)) x → Extremal (Positive.pair (1/2^k)) (flipAt x i)) := by
  have hs := Signed.parameter_bound hk
  have hs' : ‖(Signed.parameter k:ℂ)^2‖ ≤ 1/4096 := by
    rw [norm_pow]; nlinarith [norm_nonneg (Signed.parameter k:ℂ)]
  have hp : ‖(1/2^k:ℝ)‖ ≤ 1/2^100 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hp' : ‖((1/2^k:ℝ):ℂ)^2‖ ≤ 1/4096 := by
    rw [norm_pow,Complex.norm_real]; nlinarith [norm_nonneg (1/2^k:ℝ)]
  rw [Signed.extreme_iff hs,Signed.extreme_iff hs,Positive.extreme_iff hp,Positive.extreme_iff hp]
  exact ⟨fun h => Lower.flip hs' h i,fun h => Lower.flip hp' h i⟩

/-- On the alternating parity a flip gives a nonrecurrent extremal sequence
outside the paperfolding family, simultaneously for both representations. -/
theorem flip_alternating (k : ℕ) (hk : 100 ≤ k) {x : Signs} (hx : Paperfolding x)
    {r : ℤ} (hr : Alternates x r) (j : ℤ) :
    let y := flipAt x (r+2*j+1)
    ¬Paperfolding y ∧ ¬Repeats y ∧ Extremal (Signed.realPair (Signed.parameter k)) y ∧
      Extremal (Positive.pair (1/2^k)) y := by
  obtain ⟨hs,hp⟩ := paperfolding_pairs k hk
  obtain ⟨h₁,h₂⟩ := flip_extremal k hk (x := x) (r+2*j+1)
  have ht := h₁ ((hs.recurrent x).mpr hx).2
  have hn := flip_not_paperfolding hx hr j
  exact ⟨hn,fun h => hn ((hs.recurrent _).mp ⟨h,ht⟩),ht,h₂ ((hp.characterization x).mpr hx).2⟩

theorem nonrecurrent_extremal : ∃ y : Signs, ¬Paperfolding y ∧ ¬Repeats y ∧
    ∀ k : ℕ, 100 ≤ k → Extremal (Signed.realPair (Signed.parameter k)) y ∧
      Extremal (Positive.pair (1/2^k)) y := by
  obtain ⟨x,hx⟩ := exists_paperfolding
  obtain ⟨r,_,hr,_⟩ := hx.peel
  obtain ⟨hn,hrep,_⟩ := flip_alternating 100 le_rfl hx hr 0
  exact ⟨_,hn,hrep,fun k hk => (flip_alternating k hk hx hr 0).2.2⟩

end StrictStability.Fold
