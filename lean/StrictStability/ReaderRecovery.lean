module

public import StrictStability.ReaderParity

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F G : ℤ → ℤ}

/-- At fixed cumulative sign, the sum of the two coordinates detects the even
master bit; the first coordinate then detects the odd master bit. -/
theorem recover_bits (ha : Cumulative x a) (h : Around x c) (hf : Axis a F) (hg : Axis a G)
    (hb : Basis c a F G) {n m : ℤ} (he : a m = a n) (j : ℕ)
    (hx : (2:ℤ)^j ∣ F m-F n) (hy : (2:ℤ)^j ∣ G m-G n) : (2:ℤ)^(2*j) ∣ m-n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd := ih ((pow_dvd_pow _ (Nat.le_succ _)).trans hx) ((pow_dvd_pow _ (Nat.le_succ _)).trans hy)
    have hs : (2:ℤ)^(j+1) ∣ sumCoord F G m-sumCoord F G n := by
      rw [sumCoord,sumCoord,add_sub_add_comm]; exact dvd_add hx hy
    have hl : (2:ℤ)^(2*j+1) ∣ m-n := by
      cases j with
      | zero => exact (sum_odd ha h hb 0).detect (by simp [Aligned]) hd hs
      | succ i =>
        rw [Nat.mul_succ] at hd ⊢
        exact detect_bit ha h (sum_axis hf hg) (sum_even ha h hb i) (sum_odd ha h hb (i+1)) hd he hs
    rw [Nat.mul_succ]
    exact detect_bit ha h hf (first_even ha h hf j) (first_odd ha hb j) hl he hx

theorem recover_physical (ha : Cumulative x a) (h : Around x c) (hf : Axis a (residual F))
    (hg : Axis a (residual G)) (hb : Basis c a (residual F) (residual G)) {n m : ℤ}
    (he : a m = a n) (j : ℕ) (hx : (2:ℤ)^j ∣ F m-F n) (hy : (2:ℤ)^j ∣ G m-G n) :
    (4:ℤ)^j ∣ m-n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd := ih ((pow_dvd_pow _ (Nat.le_succ _)).trans hx) ((pow_dvd_pow _ (Nat.le_succ _)).trans hy)
    have ht : (2:ℤ)^(j+1) ∣ 2*(m-n) := by
      rw [pow_succ']; exact mul_dvd_mul_left _ ((pow_dvd_pow_of_dvd (by decide : (2:ℤ) ∣ 4) j).trans hd)
    rw [show (4:ℤ)^(j+1) = 2^(2*(j+1)) by rw [pow_mul]; norm_num]
    apply recover_bits ha h hf hg hb he
    · unfold residual; rw [sub_sub_sub_comm,← mul_sub]; exact dvd_sub hx ht
    · unfold residual; rw [sub_sub_sub_comm,← mul_sub]; exact dvd_sub hy ht

variable {d : ℕ} {path : ℤ → RawEdge d}

theorem start_rows (h : Joins src dst path) (s : Samples path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) (n : ℤ) :
    Rows (cumulative path) (residual s.X) (residual s.Y) 0 n := by
  have aux (f : Choice → ℕ) (F : ℤ → ℤ) (hf : ∀ n, F (n+1) = F n + f (path n).1) (m : ℤ) :
      jump (cumulative path) (residual F) 0 m = ((f (path m).1 : ℤ) - 2) * signZ (target (path m).1).2 := by
    unfold jump residual cumulative dst
    rw [pow_zero,hf]; ring
  let z (f : Choice → ℕ) (u : Choice) := ((f u : ℤ)-2)*signZ (target u).2
  have hp : ∀ u v : Choice, u.1.1+1 = v.1.1 →
      Axes 1 (z deltaX u) (z deltaY u) (z deltaX v) (z deltaY v) := by
    unfold z Axes; decide
  simp only [Rows,Nat.mul_zero,pow_zero,aux deltaX _ hX,aux deltaY _ hY]
  exact hp _ _ (congrArg Prod.fst (h n))

end StrictStability.Reader
