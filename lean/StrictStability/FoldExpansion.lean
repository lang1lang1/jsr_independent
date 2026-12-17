module

public import StrictStability.FoldJet

@[expose] public section

/-! From finite Taylor expansions of the actual weights to uniform loss. -/

noncomputable section
namespace StrictStability.Fold.Loss

abbrev Jets := ℕ → Signs → ℤ → ℕ → Jet

def tail (L : Tail) (J : Jets) : Tail := fun j s x a n =>
  remainder (fun t => L j t x a n) (J j x a n) s

def losses (f : Form ℂ) (p : ℕ) : Tail := fun j s x a n =>
  -Real.log (weight (Form.bar^[j] f) (s : ℂ) p x a n)

structure Expansion (pos : Bool) (L : Tail) (J : Jets) : Prop where
  approx : ∀ j x a n, Expands (fun s => L j s x a n) (J j x a n)
  cut : ∀ j s, Small s → ∀ x a n k, k ≤ n →
    tail L J j s x a k + tail L J j s x (a+k) (n-k) - 2^65*s^5 ≤ tail L J j s x a n
  low : ∀ j s, Small s → ∀ x a n, layer pos s x a n - 2^70 ≤ (J j x a n).eval s
  high : ∀ j s, Small s → ∀ x a n, higher pos s x a n - 2^60*s^3 ≤ (J j x a n).high s

theorem tail_unit {f : Form ℂ} {p : ℕ} {pos : Bool} {J : Jets}
    (h : Expansion pos (losses f p) J) (j : ℕ) (s : ℝ) (x : Signs) (a : ℤ) (n : ℕ) (hn : n ≤ 1) :
    tail (losses f p) J j s x a n = 0 := by
  have he (t : ℝ) : losses f p j t x a n = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp [losses, weight]
  obtain ⟨C,hC,hc⟩ := h.approx j x a n
  simp only [remainder, he, zero_sub, abs_neg, Jet.eval] at hc
  obtain ⟨h₁,h₂,h₃⟩ := jet_unique hC hc
  simp [tail, remainder, he, Jet.eval, h₁,h₂,h₃]

theorem tail_small {f : Form ℂ} {p : ℕ} {pos : Bool} {J : Jets}
    (h : Expansion pos (losses f p) J) (j : ℕ) (s : ℝ) (hs : Small s) (x : Signs) (a : ℤ) (n : ℕ) :
    -((n:ℝ)*2^65*s^5) ≤ tail (losses f p) J j s x a n := by
  induction n with
  | zero => simp [tail_unit h j s x a 0 (by decide)]
  | succ n ih =>
    have hcut := h.cut j s hs x a (n+1) n (by omega)
    rw [Nat.add_sub_cancel_left, tail_unit h _ _ _ _ 1 (by decide)] at hcut
    push_cast
    linarith

theorem estimates {f : Form ℂ} {p : ℕ} {pos : Bool} {J : Jets}
    (h : Expansion pos (losses f p) J) : TailEstimates pos (tail (losses f p) J) := by
  constructor
  · intro j s hs x a n hn
    have hs₀ := hs.1
    have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn.le
    have h₅ : 0 ≤ s^5 := by positivity
    linarith [tail_small h j s hs x a n, mul_le_mul_of_nonneg_right hn' h₅]
  · intro j s hs x a n k hk
    have hs₀ := hs.1
    linarith [h.cut j s hs x a n k hk, show 0 < s^5 by positivity]
  · intro j s hs x a n hn hg
    obtain ⟨l,r,m,hl,hr,hlen,hsp,hdec⟩ := clean_descent hg hn
    let y := retained x (a+l)
    refine ⟨y, m, by omega, hsp, ?_⟩
    have he (t : ℝ) (ht : Small t) : losses f p j t x (a+l) (2*m+1) =
        losses f p (j+1) (t^2) y 0 m := by
      have he' (g : Form ℂ) : read g (t : ℂ) x (a+l) (2*m+1) = read g.bar (↑(t^2) : ℂ) y 0 m := by
        have hh := hdec g (Real.sqrt t : ℂ)
        rw [← Complex.ofReal_pow, Real.sq_sqrt ht.1.le, ← Complex.ofReal_pow] at hh
        exact hh
      rw [losses, losses, weight, weight, he', he', Function.iterate_succ_apply']
      rfl
    have htail : tail (losses f p) J j s x (a+l) (2*m+1) =
        tail (losses f p) J (j+1) (s^2) y 0 m + (J (j+1) y 0 m).high (s^2) :=
      square_tail (h.approx _ _ _ _) (h.approx _ _ _ _) he s hs
    have hleft := h.cut j s hs x a n l (by omega)
    have hright := h.cut j s hs x (a+l) (n-l) (2*m+1) (by omega)
    rw [tail_unit h _ _ _ _ _ hl] at hleft
    rw [tail_unit h _ _ _ _ _ (show n-l-(2*m+1) ≤ 1 by omega), htail] at hright
    have hhigh := h.high (j+1) (s^2) hs.sq y 0 m
    have hs₀ := hs.1
    have h₅ : 0 ≤ s^5 := by positivity
    have h₆ : (s^2)^3 ≤ s^5 := by rw [← pow_mul]; exact pow_le_pow_of_le_one hs₀.le (by linarith [hs.2]) (by decide)
    linarith

theorem loss_of_expansion {f : Form ℂ} {p : ℕ} {pos : Bool} {J : Jets}
    (h : Expansion pos (losses f p) J) (j : ℕ) (s : ℝ) (hs : Small s) :
    LossEstimate (weight (Form.bar^[j] f) (s : ℂ) p) := by
  apply loss_of_tail (estimates h) j s hs
  intro x a n
  have hl := h.low j s hs x a n
  rw [tail, remainder, losses]
  linarith

theorem characterization {f : Form ℂ} {p : ℕ} {pos : Bool} {J : Jets}
    (h : Expansion pos (losses f p) J) (s : ℝ) (hs : Small s) (x : Signs) :
    Repeats x ∧ Lower (weight f (s : ℂ) p) x ↔ Paperfolding x := by
  have he : (Real.sqrt s : ℂ)^2 = (s : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hs.1.le]
  have hr : ‖(Real.sqrt s : ℂ)^2‖ ≤ 1/256 := by
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    linarith [hs.2]
  have hall (j : ℕ) : LossEstimate (weight (Form.bar^[j] f) (((Real.sqrt s : ℂ)^2)^(2^j : ℕ)) p) := by
    rw [he, ← Complex.ofReal_pow]
    apply loss_of_expansion h
    induction j with
    | zero => simpa using hs
    | succ j ih => rw [pow_succ, pow_mul]; exact ih.sq
  simpa only [he] using weight_iff_paperfolding p f _ hr hall x

end StrictStability.Fold.Loss
