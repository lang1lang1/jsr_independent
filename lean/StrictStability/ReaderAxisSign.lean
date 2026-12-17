module

public import StrictStability.ReaderDirections

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F G : ℤ → ℤ} {j : ℕ} {n m : ℤ}

/-- For aligned arguments the low `2*j` bits are already zero, so determining
bit `2*j` does not need the value of the cumulative sign. -/
theorem axis_even (ha : Cumulative x a) (hc : Around x c)
    (hb : Basis c a (residual F) (residual G)) (hn : Aligned c (2*j) n)
    (hm : Aligned c (2*j) m) (hs : (2:ℤ)^(j+1) ∣ (F m-F n)+(G m-G n)) :
    (2:ℤ)^(2*j+1) ∣ m-n := by
  have hd : (2:ℤ)^(2*j) ∣ m-n := by
    rw [show m-n = (m-c (2*j))-(n-c (2*j)) by omega]; exact dvd_sub hm hn
  have ht : (2:ℤ)^(j+1) ∣ 4*(m-n) := by
    rw [pow_succ']; exact mul_dvd_mul (by decide) ((pow_dvd_pow _ (by omega)).trans hd)
  apply (sum_odd ha hc hb j).detect hn hd
  unfold sumCoord residual
  convert dvd_sub hs ht using 1; ring

/-- The character on each axis is independent of the higher binary digits. -/
theorem axis_same (ha : Cumulative x a) (hc : Around x c) (hf : Axis a (residual F))
    (hb : Basis c a (residual F) (residual G)) (hn : Aligned c (2*j) n)
    (hm : Aligned c (2*j) m) (hx : (2:ℤ)^(j+1) ∣ F m-F n) (hy : (2:ℤ)^(j+1) ∣ G m-G n) :
    (2:ℤ)^(2*j+2) ∣ m-n := by
  have hd := axis_even ha hc hb hn hm (dvd_add hx hy)
  have ht : (2:ℤ)^(j+1) ∣ residual F m-residual F n := by
    rw [residual,residual,sub_sub_sub_comm,← mul_sub,pow_succ']
    rw [pow_succ'] at hx
    exact dvd_sub hx (mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega)).trans hd))
  have ho := first_odd ha hb j
  by_cases hl : Aligned c (2*j+1) n
  · exact ho.detect hl hd ht
  have hp := prev_grid hc hn hl
  have hv := equal_jump ha hc hf (first_even ha hc hf j) (m := m-2^(2*j))
    (hp.lower hc (Nat.le_succ _)) (by simpa using hd)
  rw [sub_add_cancel,sub_add_cancel] at hv
  have hh := ho.detect hp (m := m-2^(2*j)) (by simpa using hd) (by simpa using dvd_sub ht hv)
  simpa using hh

theorem near_difference {u v : ℤ} {c : Center} (hu : Near c u j) (hv : Near c v j)
    (hu' : ¬ Near c u (j+1)) (hv' : ¬ Near c v (j+1)) (hc : Coherent c) :
    (2:ℤ)^(j+1) ∣ u-v := by
  obtain ⟨p,hp⟩ := hu.sub (hc (Nat.le_succ j) : Near c (c (j+1)) j)
  obtain ⟨q,hq⟩ := hv.sub (hc (Nat.le_succ j) : Near c (c (j+1)) j)
  have h₁ : ¬ 2 ∣ p := fun hd => hu' (by rw [Near,hp,pow_succ]; exact mul_dvd_mul_left _ hd)
  have h₂ : ¬ 2 ∣ q := fun hd => hv' (by rw [Near,hq,pow_succ]; exact mul_dvd_mul_left _ hd)
  rw [show u-v = (u-c (j+1))-(v-c (j+1)) by omega,hp,hq,← mul_sub,pow_succ]
  exact mul_dvd_mul_left _ (by omega)

theorem odd_layer (hc : Around x c) (hn : Aligned c (2*j) n) (hs : ¬ Aligned c (2*j+1) n) :
    ∃ k, n = point c (2*j) k := by
  obtain ⟨p,hp⟩ := prev_grid hc hn hs
  rw [pow_succ] at hp
  exact ⟨p,by unfold point; linear_combination hp⟩

theorem Spot.away {t : ℤ} (hs : Spot c j t n) (hc : Coherent c) : ¬ Near c n (j+1) := by
  intro he
  obtain ⟨k,hk⟩ := he.sub (hc (Nat.le_succ _) : Near c (c (j+2)) (j+1))
  obtain ⟨p,hp⟩ := hs
  rw [pow_succ] at hk
  rw [pow_succ,pow_succ] at hp
  have hbad : (2:ℤ)^j * (2*k) = 2^j*(2*t+1+4*p) := by linear_combination hp-hk
  have := mul_left_cancel₀ (by positivity : (2:ℤ)^j ≠ 0) hbad
  omega

end StrictStability.Reader
