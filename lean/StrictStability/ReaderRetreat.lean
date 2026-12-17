module

public import StrictStability.ReaderCongruence

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F : ℤ → ℤ}

/-- Retreat to the preceding grid point without affecting a difference of positions. -/
theorem retreat (ha : Cumulative x a) (h : Around x c) (hf : Axis a F) {k : ℕ} {n m : ℤ}
    (hd : (2:ℤ)^(k+1) ∣ m-n) (he : a m = a n) :
    ∃ r s, Aligned c k r ∧ s-r = m-n ∧ F s-F r = F m-F n := by
  have aux (i : ℕ) (n m : ℤ) (hd : (2:ℤ)^(k+1) ∣ m-n) (he : a m = a n)
      (hi : Aligned c k (n-i)) : ∃ r s, Aligned c k r ∧ s-r = m-n ∧ F s-F r = F m-F n := by
    induction i generalizing n m with
    | zero => exact ⟨n,m,by simpa using hi,rfl,rfl⟩
    | succ i ih =>
      by_cases hn : Aligned c k n
      · exact ⟨n,m,hn,rfl,rfl⟩
      obtain ⟨ha',hf'⟩ := back_step ha h hf hn hd he
      obtain ⟨r,s,hr,hs,hh⟩ := ih (n-1) (m-1) (by simpa using hd) ha'
        (by rw [show n-1-i = n-(↑(i+1:ℕ)) by omega]; exact hi)
      exact ⟨r,s,hr,by omega,hh.trans hf'⟩
  let i := ((n-c k)%2^k).toNat
  have hi : (i:ℤ) = (n-c k)%2^k := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  apply aux i n m hd he
  rw [Aligned,hi,Int.emod_def]
  exact ⟨(n-c k)/2^k,by ring⟩

theorem prev_grid (h : Around x c) {k : ℕ} {n : ℤ} (hn : Aligned c k n)
    (hne : ¬ Aligned c (k+1) n) : Aligned c (k+1) (n-2^k) := by
  obtain ⟨q,hq⟩ : (2:ℤ)^k ∣ n-c (k+1) := by
    rw [show n-c (k+1) = n-c k-(c (k+1)-c k) by omega]
    exact dvd_sub hn (h.residue (Nat.le_succ _))
  have ho : ¬ 2 ∣ q := by
    intro he
    apply hne
    rw [Aligned,hq,pow_succ]; exact mul_dvd_mul_left _ he
  rw [Aligned,pow_succ,show n-2^k-c (k+1) = n-c (k+1)-2^k by omega,hq]
  refine ⟨q/2,?_⟩
  have he : q-1 = 2*(q/2) := by omega
  linear_combination (2:ℤ)^k * he

theorem Cumulative.even_diff (ha : Cumulative x a) (n m : ℤ) : 2 ∣ a m - a n := by
  have hs (i : ℤ) := sq_eq_one_iff.mp (show a i ^ 2 = 1 by rw [pow_two,ha.sq])
  have := hs n; have := hs m; omega

theorem equal_jump (ha : Cumulative x a) (h : Around x c) (hf : Axis a F) {k j : ℕ}
    (hk : ∀ n, Aligned c k n → (2:ℤ)^j ∣ jump a F k n)
    {n m : ℤ} (hn : Aligned c k n) (hd : (2:ℤ)^(k+1) ∣ m-n) :
    (2:ℤ)^(j+1) ∣ (F (m+2^k)-F (n+2^k)) - (F m-F n) := by
  have eq (r : ℤ) : F (r+2^k) - F r = jump a F k r * a r := by rw [jump,mul_assoc,ha.sq,mul_one]
  rw [show (F (m+2^k)-F (n+2^k)) - (F m-F n) =
      (F (m+2^k)-F m) - (F (n+2^k)-F n) by omega,eq,eq,jump_period ha h hf hn hd,← mul_sub,pow_succ]
  exact mul_dvd_mul (hk _ hn) (ha.even_diff _ _)

end StrictStability.Reader

