module

public import StrictStability.ReaderBlocks

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F : ℤ → ℤ}

/-- Ratio of the two initial cumulative signs when two half-blocks are joined. -/
def ratioAt (a : ℤ → ℤ) (k : ℕ) (n : ℤ) := a (n+2^k) * a n

def jump (a F : ℤ → ℤ) (k : ℕ) (n : ℤ) := (F (n+2^k) - F n) * a n

theorem Cumulative.ratio_sq (ha : Cumulative x a) (k : ℕ) (n : ℤ) :
    ratioAt a k n * ratioAt a k n = 1 := by
  rw [ratioAt,mul_mul_mul_comm,ha.sq,ha.sq,one_mul]

theorem Cumulative.opposite (ha : Cumulative x a) (h : Around x c) {k : ℕ} {n : ℤ}
    (hn : Aligned c (k+1) n) : ratioAt a k (n+2^(k+1)) = -ratioAt a k n := by
  have he : inside a k (n+2^(k+1)) = inside a k n := by
    cases k with
    | zero => simp [inside, ha.sq]
    | succ k =>
      have hl := hn.lower h (Nat.le_succ _)
      have hs := hn.shift.lower h (Nat.le_succ _)
      have hm := h.midpoint hl.shift
      rw [show n+2^(k+1)+2^(k+1) = n+2^(k+1+1) by ring, h.midpoint hl, neg_neg] at hm
      rw [ha.inside_succ h _ _ hs,ha.inside_succ h _ _ hl,hm]
  rw [ratioAt, ratioAt, ha.half, ha.half, he, h.midpoint hn, mul_neg]

theorem Cumulative.join (ha : Cumulative x a) (F : ℤ → ℤ) (k : ℕ) (n : ℤ) :
    jump a F (k+1) n = jump a F k n + ratioAt a k n * jump a F k (n+2^k) := by
  unfold jump ratioAt
  rw [pow_succ,show n+2^k * 2 = n+2^k+2^k by ring]
  linear_combination -a n * (F (n+2^k+2^k) - F (n+2^k)) * ha.sq (n+2^k)

/-- Each component of the drift-free increment alternates between the two axes. -/
def Axis (a F : ℤ → ℤ) := ∀ n, jump a F 0 (n+2) = jump a F 0 n

theorem Cumulative.period (ha : Cumulative x a) (h : Around x c) (hf : Axis a F)
    {k : ℕ} {n : ℤ} (hn : Aligned c k n) : jump a F k (n+2^(k+1)) = jump a F k n := by
  induction k generalizing n with
  | zero => exact hf n
  | succ k ih =>
    have hl := hn.lower h (Nat.le_succ _)
    have hs := hn.shift.lower h (Nat.le_succ _)
    rw [show n+2^(k+1+1) = n+2^(k+1)+2^(k+1) by ring,
      ha.join,ha.join,ha.opposite h hn.shift,ha.opposite h hn,neg_neg,
      ih hs,ih hl,show n+2^(k+1)+2^(k+1)+2^k = n+2^k+2^(k+1)+2^(k+1) by ring,
      ih (show Aligned c k (n+2^k+2^(k+1)) by rw [add_right_comm]; exact hs.shift),ih hl.shift]

theorem Cumulative.quarter (ha : Cumulative x a) (h : Around x c) (hf : Axis a F)
    {k : ℕ} {n : ℤ} (hn : Aligned c (k+2) n) :
    jump a F (k+2) n = 2 * jump a F k n ∨
    jump a F (k+2) n = 2 * ratioAt a k n * jump a F k (n+2^k) := by
  have hl := hn.lower h (Nat.le_succ _)
  have hh := (hl.lower h (Nat.le_succ _)).shift
  rw [ha.join,ha.join,ha.join,ha.opposite h hl,ha.period h hf (hl.lower h (Nat.le_succ _)),
    show n+2^(k+1)+2^k = n+2^k+2^(k+1) by ring,ha.period h hf hh]
  have he : ratioAt a (k+1) n = 1 ∨ ratioAt a (k+1) n = -1 := by
    have hs := ha.ratio_sq (k+1) n
    exact sq_eq_one_iff.mp (by rw [pow_two, hs])
  rcases he with he | he
  · left; rw [he]; ring
  · right; rw [he]; ring

/-- Every complete aligned block of length `4^j` has zero displacement modulo `2^j`. -/
theorem Cumulative.divisible (ha : Cumulative x a) (h : Around x c) (hf : Axis a F)
    {j : ℕ} {n : ℤ} (hn : Aligned c (2*j) n) : (2:ℤ)^j ∣ F (n+4^j) - F n := by
  have hd (k : ℕ) (m : ℤ) (hm : Aligned c (2*k) m) : (2:ℤ)^k ∣ jump a F (2*k) m := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ] at hm ⊢
      have hl := hm.lower h (show 2*k ≤ 2*k+2 by omega)
      rw [pow_succ']
      rcases ha.quarter h hf hm with he | he
      · rw [he]; exact mul_dvd_mul_left _ (ih _ hl)
      · rw [he, mul_assoc]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih _ hl.shift) _)
  have ht := dvd_mul_of_dvd_left (hd j n hn) (a n)
  rw [jump, mul_assoc, ha.sq, mul_one, pow_mul, show (2:ℤ)^2 = 4 by decide] at ht
  exact ht

end StrictStability.Reader

