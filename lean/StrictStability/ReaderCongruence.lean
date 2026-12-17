module

public import StrictStability.ReaderAxes

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F G : ℤ → ℤ}

theorem Aligned.add_mul {k : ℕ} {n : ℤ} (hn : Aligned c k n) (t : ℤ) :
    Aligned c k (n+2^k*t) := by
  rw [Aligned, add_sub_right_comm]
  exact dvd_add hn (dvd_mul_right _ _)

theorem blocks_congr {k : ℕ} {d : ℤ} (hF : ∀ n, Aligned c k n → d ∣ F (n+2^k) - F n)
    {n m : ℤ} (hn : Aligned c k n) (hm : Aligned c k m) : d ∣ F n - F m := by
  obtain ⟨t,ht⟩ : (2:ℤ)^k ∣ n-m := by
    rw [show n-m = (n-c k) - (m-c k) by omega]; exact dvd_sub hn hm
  rw [show n = m+2^k*t by omega]
  clear ht hn
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    have he := hF _ (hm.add_mul t)
    rw [show m+2^k*(↑t+1) = m+2^k*↑t+2^k by ring]
    simpa using dvd_add he ih
  | pred t ih =>
    have he := hF _ (hm.add_mul (-↑t-1))
    rw [show m+2^k*(-↑t-1)+2^k = m+2^k*(-↑t) by ring] at he
    simpa using dvd_sub ih he

theorem jump_period (ha : Cumulative x a) (h : Around x c) (hf : Axis a F)
    {k : ℕ} {n m : ℤ} (hn : Aligned c k n) (hd : (2:ℤ)^(k+1) ∣ m-n) :
    jump a F k m = jump a F k n := by
  obtain ⟨q,hq⟩ := hd
  rw [show m = n+2^(k+1)*q by omega]
  clear hq
  have hl (i : ℤ) : Aligned c k (n+2^(k+1)*i) := by
    rw [pow_succ,mul_assoc]; exact hn.add_mul _
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show n+2^(k+1)*(↑q+1) = n+2^(k+1)*↑q+2^(k+1) by ring,ha.period h hf (hl _),ih]
  | pred q ih =>
    rw [← ha.period h hf (hl _), show n+2^(k+1)*(-↑q-1)+2^(k+1) = n+2^(k+1)*(-↑q) by ring,ih]

theorem Around.off_eq (h : Around x c) {k : ℕ} {n m : ℤ} (hn : ¬ Aligned c k n)
    (hd : (2:ℤ)^(k+1) ∣ m-n) : x m = x n := by
  obtain ⟨j,hj,t,rfl⟩ := h.outside hn
  obtain ⟨q,hq⟩ : (2:ℤ)^(j+2) ∣ m-point c j t := (pow_dvd_pow _ (by omega)).trans hd
  rw [show m = point c j (t+2*q) by
    rw [pow_succ,pow_succ] at hq; unfold point at hq ⊢; linear_combination hq,h.repeat]

/-- Off the next coarser grid, equal cumulative signs and equal residues
allow the last step to be undone with identical displacements. -/
theorem back_step (ha : Cumulative x a) (h : Around x c) (hf : Axis a F) {k : ℕ} {n m : ℤ}
    (hn : ¬ Aligned c k n) (hd : (2:ℤ)^(k+1) ∣ m-n) (he : a m = a n) :
    a (m-1) = a (n-1) ∧ F (m-1) - F (n-1) = F m - F n := by
  have aux (j : ℤ) : a (j-1) = a j * signZ (x j) := by
    have ht := ha.next (j-1)
    rw [sub_add_cancel] at ht
    rw [ht,mul_assoc,signZ_sq,mul_one]
  have hs : a (m-1) = a (n-1) := by rw [aux,aux n,he,h.off_eq hn hd]
  have hl := jump_period ha h hf (k := 0) (n := n-1) (m := m-1) (by simp [Aligned])
    (by rw [show m-1-(n-1) = m-n by omega]; exact (pow_dvd_pow _ (by omega)).trans hd)
  rw [jump,jump,pow_zero,sub_add_cancel,sub_add_cancel,hs] at hl
  have hne : a (n-1) ≠ 0 := fun hz => by have := ha.sq (n-1); rw [hz] at this; contradiction
  have := mul_right_cancel₀ hne hl
  exact ⟨hs,by omega⟩

end StrictStability.Reader
