module

public import StrictStability.ReaderOffsets

@[expose] public section

namespace StrictStability.Reader
open Fold

/-- Two orthogonal signed coordinate rows of the same size. -/
def Axes (s x y u v : ℤ) :=
  (x*x = s*s ∧ y = 0 ∧ u = 0 ∧ v*v = s*s) ∨ (x = 0 ∧ y*y = s*s ∧ u*u = s*s ∧ v = 0)

def Rows (a F G : ℤ → ℤ) (j : ℕ) (n : ℤ) :=
  Axes (2^j) (jump a F (2*j) n) (jump a G (2*j) n)
    (jump a F (2*j) (n+2^(2*j))) (jump a G (2*j) (n+2^(2*j)))

variable {c : Center} {x : Signs} {a F G : ℤ → ℤ}

theorem Cumulative.expand (ha : Cumulative x a) (h : Around x c) (hf : Axis a F)
    {k : ℕ} {n : ℤ} (hn : Aligned c (k+2) n) :
    jump a F (k+2) n = (1+ratioAt a (k+1) n)*jump a F k n +
      (1-ratioAt a (k+1) n)*ratioAt a k n*jump a F k (n+2^k) := by
  have hl := hn.lower h (Nat.le_succ _)
  have hh := (hl.lower h (Nat.le_succ _)).shift
  rw [ha.join,ha.join,ha.join,ha.opposite h hl,ha.period h hf (hl.lower h (Nat.le_succ _)),
    show n+2^(k+1)+2^k = n+2^k+2^(k+1) by ring,ha.period h hf hh]
  ring

theorem Cumulative.expand_second (ha : Cumulative x a) (h : Around x c) (hf : Axis a F)
    {k : ℕ} {n : ℤ} (hn : Aligned c (k+2) n) :
    jump a F (k+2) (n+2^(k+2)) = (1-ratioAt a (k+1) n)*jump a F k n +
      (1+ratioAt a (k+1) n)*ratioAt a k n*jump a F k (n+2^k) := by
  have hl := hn.lower h (Nat.le_succ _)
  have hh := hl.lower h (Nat.le_succ _)
  have hs := hl.shift.lower h (Nat.le_succ _)
  rw [ha.expand h hf hn.shift,ha.opposite h hn,
    show n+2^(k+2) = n+2^(k+1)+2^(k+1) by ring,ha.opposite h hl.shift,ha.opposite h hl,
    ha.period h hf hs,ha.period h hf hh,
    show n+2^(k+1)+2^(k+1)+2^k = n+2^k+2^(k+1)+2^(k+1) by ring,
    ha.period h hf (show Aligned c k (n+2^k+2^(k+1)) by rw [add_right_comm]; exact hs.shift),
    ha.period h hf hh.shift]
  ring

private theorem axes_step {s x y u v p q : ℤ} (h : Axes s x y u v)
    (hp : p*p = 1) (hq : q*q = 1) :
    Axes (s*2) ((1+q)*x+(1-q)*p*u) ((1+q)*y+(1-q)*p*v)
      ((1-q)*x+(1+q)*p*u) ((1-q)*y+(1+q)*p*v) := by
  have hq' := sq_eq_one_iff.mp (show q^2 = 1 by rw [pow_two,hq])
  have hmul (z : ℤ) (hz : z*z = s*s) : 2*p*z*(2*p*z) = s*2*(s*2) := by
    linear_combination 4*z^2*hp + 4*hz
  have hdbl (z : ℤ) (hz : z*z = s*s) : 2*z*(2*z) = s*2*(s*2) := by
    linear_combination 4*hz
  rcases h with ⟨hx,rfl,rfl,hv⟩ | ⟨rfl,hy,hu,rfl⟩ <;> rcases hq' with rfl | rfl
  · left; norm_num; exact ⟨hdbl _ hx, hmul _ hv⟩
  · right; norm_num; exact ⟨hmul _ hv, hdbl _ hx⟩
  · right; norm_num; exact ⟨hdbl _ hy, hmul _ hu⟩
  · left; norm_num; exact ⟨hmul _ hu, hdbl _ hy⟩
theorem Cumulative.rows (ha : Cumulative x a) (h : Around x c) (hf : Axis a F) (hg : Axis a G)
    (h0 : ∀ n, Rows a F G 0 n) (j : ℕ) (n : ℤ) (hn : Aligned c (2*j) n) : Rows a F G j n := by
  induction j generalizing n with
  | zero => exact h0 n
  | succ j ih =>
    rw [Nat.mul_succ] at hn
    have hi := ih n (hn.lower h (by omega))
    rw [Rows,Nat.mul_succ,pow_succ _ j,ha.expand h hf hn,ha.expand h hg hn,
      ha.expand_second h hf hn,ha.expand_second h hg hn]
    exact axes_step hi (ha.ratio_sq _ _) (ha.ratio_sq _ _)

end StrictStability.Reader

