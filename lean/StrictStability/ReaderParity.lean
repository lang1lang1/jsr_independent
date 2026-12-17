module

public import StrictStability.ReaderBits

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F G : ℤ → ℤ}

def sumCoord (F G : ℤ → ℤ) (n : ℤ) := F n + G n

theorem jump_sum (a F G : ℤ → ℤ) (k : ℕ) (n : ℤ) : jump a (sumCoord F G) k n =
    jump a F k n + jump a G k n := by unfold jump sumCoord; ring

theorem sum_axis (hf : Axis a F) (hg : Axis a G) : Axis a (sumCoord F G) := by
  intro n; rw [jump_sum,jump_sum,hf n,hg n]

theorem centered_aligned (h : Around x c) {k : ℕ} {n : ℤ} (hn : Aligned c k n) :
    ∃ r, Aligned c (k+1) r ∧ (n = r ∨ n = r + 2^k) := by
  by_cases he : Aligned c (k+1) n
  · exact ⟨n,he,.inl rfl⟩
  · exact ⟨_,prev_grid h hn he,.inr (by omega)⟩

theorem jump_odd (ha : Cumulative x a) {k j : ℕ}
    (hh : ∀ n, Aligned c k n → jump a F k n * jump a F k n = 2^j * 2^j) : OddJump c F k j := by
  intro n hn
  have he : (F (n+2^k)-F n)^2 = ((2:ℤ)^j)^2 := by
    have hs := hh n hn
    rw [jump,mul_mul_mul_comm,ha.sq,mul_one] at hs
    simpa only [pow_two] using hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with ht | ht
  · simp [ht]
  · rw [ht,pow_succ]; exact ⟨-1,by ring⟩

def Basis (c : Center) (a F G : ℤ → ℤ) := ∀ j n, Aligned c (2*j+1) n → Rows a F G j n

theorem sum_odd (ha : Cumulative x a) (h : Around x c) (hb : Basis c a F G) (j : ℕ) :
    OddJump c (sumCoord F G) (2*j) j := by
  refine jump_odd ha fun n hn => ?_
  obtain ⟨r,hr,hg⟩ := centered_aligned h hn
  rw [jump_sum]
  rcases hb j r hr with ⟨hx,hy,hu,hv⟩ | ⟨hx,hy,hu,hv⟩ <;>
    rcases hg with rfl | rfl <;> simp_all only [zero_add, add_zero]

theorem first_odd (ha : Cumulative x a) (hb : Basis c a F G) (j : ℕ) :
    OddJump c F (2*j+1) j := by
  refine jump_odd ha fun n hn => ?_
  rw [ha.join]
  rcases hb j n hn with ⟨hx,_,hu,_⟩ | ⟨hx,_,hu,_⟩
  · rw [hu,mul_zero,add_zero,hx]
  · rw [hx,zero_add,mul_mul_mul_comm,ha.ratio_sq,one_mul,hu]

theorem sum_even (ha : Cumulative x a) (h : Around x c) (hb : Basis c a F G) (j : ℕ)
    (n : ℤ) (hn : Aligned c (2*j+1) n) : (2:ℤ)^(j+1) ∣ jump a (sumCoord F G) (2*j+1) n := by
  have hl := hn.lower h (Nat.le_succ _)
  have hd := sum_odd ha h hb j
  have he := dvd_add (hd n hl) (hd _ hl.shift)
  rw [jump,pow_succ _ (2*j),show n+2^(2*j)*2 = n+2^(2*j)+2^(2*j) by ring]
  apply dvd_mul_of_dvd_left
  convert dvd_add he (dvd_refl ((2:ℤ)^(j+1))) using 1
  ring

theorem first_even (ha : Cumulative x a) (h : Around x c) (hf : Axis a F) (j : ℕ)
    (n : ℤ) (hn : Aligned c (2*j) n) : (2:ℤ)^j ∣ jump a F (2*j) n := by
  rw [jump,pow_mul,show (2:ℤ)^2 = 4 by decide]
  exact dvd_mul_of_dvd_left (ha.divisible h hf hn) _

end StrictStability.Reader
