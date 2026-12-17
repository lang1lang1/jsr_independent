module

public import StrictStability.FoldTail

@[expose] public section

/-! Uniqueness of the finite Taylor jet and compatibility with scale squaring. -/

noncomputable section
namespace StrictStability.Fold.Loss

structure Jet where
  q : ℝ
  u : ℝ
  v : ℝ

def Jet.eval (J : Jet) (s : ℝ) := J.q*s^2 + J.u*s^3 + J.v*s^4

def Jet.high (J : Jet) (s : ℝ) := J.u*s^3 + J.v*s^4

def remainder (L : ℝ → ℝ) (J : Jet) (s : ℝ) := L s - J.eval s

private theorem vanishes {a b c C : ℝ} (hC : 0 ≤ C)
    (he : ∀ s, Small s → |a+b*s+c*s^2| ≤ C*s) : a = 0 := by
  by_contra ha
  let M := C+|b|+|c|+1
  have hm : 0 < M := by unfold M; positivity
  have hab := abs_pos.mpr ha
  let s := min (1/2^200 : ℝ) (|a| / (2*M))
  have hs : 0 < s := by unfold s; positivity
  have hss : Small s := ⟨hs,min_le_left _ _⟩
  have hsm : s ≤ 1 := by linarith [hss.2]
  have h₀ := (le_div_iff₀ (by positivity : 0 < 2*M)).mp (show s ≤ |a|/(2*M) from min_le_right _ _)

  have hh := abs_sub_le (a+b*s+c*s^2) (0:ℝ) (b*s+c*s^2)
  rw [add_assoc, add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at hh
  have h₂ := abs_add_le (b*s) (c*s^2)
  rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg (by positivity : 0 ≤ s^2)] at h₂
  rw [← add_assoc] at hh
  unfold M at h₀
  nlinarith [he s hss, mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith) (abs_nonneg c)]

theorem jet_unique {a b c C : ℝ} (hC : 0 ≤ C)
    (he : ∀ s, Small s → |a*s^2+b*s^3+c*s^4| ≤ C*s^5) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₂ (s : ℝ) (hs : Small s) : |a+b*s+c*s^2| ≤ C*s^3 := by
    have hs₀ := hs.1
    apply le_of_mul_le_mul_right _ (show 0 < s^2 by positivity)

    have hh := he s hs
    rw [show a*s^2+b*s^3+c*s^4 = (a+b*s+c*s^2)*s^2 by ring, abs_mul,
      abs_of_pos (show 0 < s^2 by positivity)] at hh
    exact hh.trans (le_of_eq (by ring))
  have ha : a = 0 := vanishes hC fun s hs => (h₂ s hs).trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hs.1.le (by linarith [hs.2]) (by decide : 3 ≠ 0)) hC)
  subst a
  have h₃ (s : ℝ) (hs : Small s) : |b+c*s+0*s^2| ≤ C*s^2 := by
    have hh := h₂ s hs
    rw [show 0+b*s+c*s^2 = (b+c*s+0*s^2)*s by ring, abs_mul, abs_of_pos hs.1] at hh
    exact le_of_mul_le_mul_right (hh.trans (le_of_eq (by ring))) hs.1
  have hb : b = 0 := vanishes hC fun s hs => (h₃ s hs).trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hs.1.le (by linarith [hs.2]) (by decide : 2 ≠ 0)) hC)
  subst b
  refine ⟨rfl,rfl,vanishes (b := 0) (c := 0) hC fun s hs => ?_⟩
  have hh := h₃ s hs
  rw [show 0+c*s+0*s^2 = (c+0*s+0*s^2)*s by ring, abs_mul, abs_of_pos hs.1] at hh
  exact le_of_mul_le_mul_right (hh.trans (le_of_eq (by ring))) hs.1

def Expands (L : ℝ → ℝ) (J : Jet) := ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Small s → |remainder L J s| ≤ C*s^5

theorem square_tail {L M : ℝ → ℝ} {A B : Jet} (hl : Expands L A) (hm : Expands M B)
    (h : ∀ s, Small s → L s = M (s^2)) (s : ℝ) (hs : Small s) :
    remainder L A s = remainder M B (s^2) + B.high (s^2) := by
  obtain ⟨C,hC,hc⟩ := hl
  obtain ⟨D,hD,hd⟩ := hm
  have aux (t : ℝ) (ht : Small t) :
      |A.q*t^2+A.u*t^3+(A.v-B.q)*t^4| ≤ (C+D+|B.u|+|B.v|)*t^5 := by
    have ht₀ := ht.1
    have ht' : t ≤ 1 := by linarith [ht.2]
    have hpow (n : ℕ) (hn : 5 ≤ n) : t^n ≤ t^5 := pow_le_pow_of_le_one ht₀.le ht' hn
    have he : A.q*t^2+A.u*t^3+(A.v-B.q)*t^4 =
        -remainder L A t + remainder M B (t^2) + B.u*t^6 + B.v*t^8 := by
      rw [remainder,remainder, h t ht, Jet.eval, Jet.eval]; ring
    rw [he]
    refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
    have hsum := abs_add_le (-remainder L A t) (remainder M B (t^2))
    rw [abs_neg] at hsum
    have hd' := hd (t^2) ht.sq
    rw [← pow_mul, show 2*5 = 10 by rfl] at hd'
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < t^6), abs_of_pos (by positivity : 0 < t^8)]
    linarith [hc t ht, mul_le_mul_of_nonneg_left (hpow 10 (by decide)) hD,
      mul_le_mul_of_nonneg_left (hpow 6 (by decide)) (abs_nonneg B.u),
      mul_le_mul_of_nonneg_left (hpow 8 (by decide)) (abs_nonneg B.v)]
  obtain ⟨h₁,h₂,h₃⟩ := jet_unique (by positivity) aux
  rw [remainder, remainder, h s hs, Jet.eval, Jet.eval, Jet.high, h₁, h₂, sub_eq_zero.mp h₃]
  ring

end StrictStability.Fold.Loss
