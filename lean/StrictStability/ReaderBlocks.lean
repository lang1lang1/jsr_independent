module

public import StrictStability.ReaderBare

@[expose] public section

namespace StrictStability.Reader
open Fold

/-- The sign convention used by the two coordinate increments. -/
def signZ (b : Bool) : ℤ := if b then 1 else -1

theorem signZ_sq (b : Bool) : signZ b * signZ b = 1 := by cases b <;> decide

theorem signZ_mul (b c : Bool) : signZ (mulSign b c) = signZ b * signZ c := by
  cases b <;> cases c <;> decide

variable {c : Center} {x : Signs} {a : ℤ → ℤ}

def Aligned (c : Center) (k : ℕ) (n : ℤ) := (2:ℤ)^k ∣ n - c k

theorem Aligned.lower (h : Around x c) {k l : ℕ} {n : ℤ} (hn : Aligned c k n) (hl : l ≤ k) :
    Aligned c l n := by
  unfold Aligned at *
  rw [show n - c l = n - c k + (c k - c l) by omega]
  exact dvd_add ((pow_dvd_pow _ hl).trans hn) (h.residue hl)

theorem Aligned.shift {k : ℕ} {n : ℤ} (hn : Aligned c k n) : Aligned c k (n + 2^k) := by
  unfold Aligned at *
  rw [add_sub_right_comm]
  exact dvd_add hn (dvd_refl _)

theorem Around.midpoint (h : Around x c) {k : ℕ} {n : ℤ} (hn : Aligned c (k+1) n) :
    signZ (x (n + 2^(k+1) + 2^k)) = -signZ (x (n + 2^k)) := by
  obtain ⟨i,hi⟩ := hn
  rw [pow_succ] at hi ⊢
  rw [show n + 2^k * 2 + 2^k = point c k (i+1) by unfold point; linear_combination hi,
      show n + 2^k = point c k i by unfold point; linear_combination hi]
  exact (by decide : ∀ a b, a ≠ b → signZ b = -signZ a) _ _ (h.flip k i)

/-- Interior product of the master signs between a block start and its final position. -/
def inside (a : ℤ → ℤ) (k : ℕ) (n : ℤ) := a (n + 2^k - 1) * a n

structure Cumulative (x : Signs) (a : ℤ → ℤ) : Prop where
  sq : ∀ n, a n * a n = 1
  next : ∀ n, a (n+1) = a n * signZ (x (n+1))

theorem Cumulative.split (ha : Cumulative x a) (k : ℕ) (n : ℤ) :
    inside a (k+1) n = inside a k n * inside a k (n + 2^k) * signZ (x (n + 2^k)) := by
  have he := ha.next (n+2^k-1)
  rw [sub_add_cancel] at he
  unfold inside
  rw [pow_succ,show n + 2^k * 2 - 1 = n + 2^k + 2^k - 1 by ring,he]

  have hs := ha.sq (n+2^k-1)
  have hz := signZ_sq (x (n+2^k))
  linear_combination -a (n + 2^k + 2^k - 1) * a n * (signZ (x (n+2^k)))^2 * hs -
    a (n + 2^k + 2^k - 1) * a n * hz

theorem Cumulative.inside_sq (ha : Cumulative x a) (k : ℕ) (n : ℤ) :
    inside a k n * inside a k n = 1 := by
  rw [inside,mul_mul_mul_comm,ha.sq,ha.sq,one_mul]

theorem Cumulative.inside_succ (h : Around x c) (ha : Cumulative x a) (k : ℕ) (n : ℤ)
    (hn : Aligned c (k+1) n) :
    inside a (k+1) n = (if k = 0 then 1 else -1) * signZ (x (n+2^k)) := by
  induction k generalizing n with
  | zero => rw [ha.split]; simp [inside, ha.sq]
  | succ k ih =>
    have hl := hn.lower h (Nat.le_succ _)
    have he : inside a (k+1) (n + 2^(k+1)) = -inside a (k+1) n := by
      rw [ih _ hl.shift, ih _ hl, h.midpoint hl, mul_neg]
    rw [ha.split, he, mul_neg, ha.inside_sq, ite_eq_right (Nat.succ_ne_zero _)]

theorem Cumulative.half (ha : Cumulative x a) (k : ℕ) (n : ℤ) :
    a (n+2^k) * a n = inside a k n * signZ (x (n+2^k)) := by
  have he := ha.next (n+2^k-1)
  rw [sub_add_cancel] at he
  rw [he,inside,mul_right_comm]

end StrictStability.Reader

