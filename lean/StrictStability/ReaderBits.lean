module

public import StrictStability.ReaderRetreat

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F : ℤ → ℤ}

/-- Move the two times back to the full bit grid. The optional final half-block
changes their displacement difference only by a multiple of the target precision. -/
theorem grid_pair (ha : Cumulative x a) (h : Around x c) (hf : Axis a F) {k j : ℕ}
    (hk : ∀ r, Aligned c k r → (2:ℤ)^j ∣ jump a F k r) {n m : ℤ}
    (hd : (2:ℤ)^(k+1) ∣ m-n) (he : a m = a n) (ht : (2:ℤ)^(j+1) ∣ F m-F n) :
    ∃ r s, Aligned c (k+1) r ∧ s-r = m-n ∧ (2:ℤ)^(j+1) ∣ F s-F r := by
  obtain ⟨r,s,hr,hs,hu⟩ := retreat ha h hf hd he
  rw [← hu] at ht
  by_cases hl : Aligned c (k+1) r
  · exact ⟨r,s,hl,hs,ht⟩
  have hp := prev_grid h hr hl
  have hv := equal_jump ha h hf hk (m := s-2^k) (hp.lower h (Nat.le_succ _))
    (by rw [show s-2^k-(r-2^k) = m-n by omega]; exact hd)
  rw [sub_add_cancel,sub_add_cancel] at hv
  exact ⟨r-2^k,s-2^k,hp,by omega,by simpa using dvd_sub ht hv⟩

def OddJump (c : Center) (F : ℤ → ℤ) (k j : ℕ) :=
  ∀ n, Aligned c k n → (2:ℤ)^(j+1) ∣ F (n+2^k)-F n-2^j

theorem OddJump.detect {k j : ℕ} (h : OddJump c F k j) {n m : ℤ} (hn : Aligned c k n)
    (hd : (2:ℤ)^k ∣ m-n) (ht : (2:ℤ)^(j+1) ∣ F m-F n) : (2:ℤ)^(k+1) ∣ m-n := by
  obtain ⟨q,hq⟩ := hd
  let f := fun i : ℤ => F i - ((i-c k)/2^k)*2^j
  have hh (r : ℤ) (hr : Aligned c k r) : (2:ℤ)^(j+1) ∣ f (r+2^k)-f r := by
    unfold f
    rw [add_sub_right_comm,Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by positivity)]
    convert h r hr using 1; ring
  have hm : m = n+2^k*q := by omega
  have hu := blocks_congr hh (show Aligned c k m by rw [hm]; exact hn.add_mul _) hn
  unfold f at hu
  have hv : (m-c k)/2^k = (n-c k)/2^k+q := by
    rw [hm,add_sub_right_comm,Int.add_mul_ediv_left _ _ (by positivity)]
  rw [hv] at hu
  have he : (2:ℤ)^j*2 ∣ 2^j*q := by
    rw [← pow_succ]
    convert dvd_sub ht hu using 1; ring
  rw [hq,pow_succ]
  exact mul_dvd_mul_left _ ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^j ≠ 0)).mp he)

theorem detect_bit (ha : Cumulative x a) (h : Around x c) (hf : Axis a F) {k j : ℕ}
    (hk : ∀ r, Aligned c k r → (2:ℤ)^j ∣ jump a F k r) (ho : OddJump c F (k+1) j)
    {n m : ℤ} (hd : (2:ℤ)^(k+1) ∣ m-n) (he : a m = a n) (ht : (2:ℤ)^(j+1) ∣ F m-F n) :
    (2:ℤ)^(k+2) ∣ m-n := by
  obtain ⟨r,s,hr,hs,hu⟩ := grid_pair ha h hf hk hd he ht
  rw [← hs] at hd ⊢
  exact ho.detect hr hd hu

end StrictStability.Reader
