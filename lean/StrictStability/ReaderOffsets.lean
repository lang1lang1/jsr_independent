module

public import StrictStability.ReaderPath

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a : ℤ → ℤ}

theorem Around.outside (h : Around x c) {k : ℕ} {n : ℤ} (hn : ¬ Aligned c k n) :
    ∃ j < k, ∃ t, n = point c j t := by
  induction k with
  | zero => simp [Aligned] at hn
  | succ k ih =>
    by_cases hl : Aligned c k n
    · obtain ⟨p,hp⟩ : (2:ℤ)^k ∣ n - c (k+1) := by
        rw [show n - c (k+1) = (n-c k) - (c (k+1)-c k) by omega]
        exact dvd_sub hl (h.residue (Nat.le_succ _))
      have ho : ¬ 2 ∣ p := by
        intro he
        apply hn
        rw [Aligned,hp,pow_succ]
        exact mul_dvd_mul_left _ he
      refine ⟨k,Nat.lt_succ_self _,p/2,?_⟩
      rw [point, show 2*(p/2)+1 = p by omega, ← hp]; omega
    · obtain ⟨j,hj,ht⟩ := ih hl
      exact ⟨j,by omega,ht⟩

theorem Around.outside_repeat (h : Around x c) {k : ℕ} {n : ℤ} (hn : ¬ Aligned c k n) :
    x (n+2^(k+1)) = x n := by
  obtain ⟨j,hj,t,rfl⟩ := h.outside hn
  obtain ⟨q,hq⟩ : (2:ℤ)^(j+2) ∣ 2^(k+1) := pow_dvd_pow _ (by omega)
  rw [show point c j t + 2^(k+1) = point c j (t+2*q) by
    rw [hq,pow_succ,pow_succ]; unfold point; ring,h.repeat]

def partialRatio (a : ℤ → ℤ) (n : ℤ) (i : ℕ) := a (n + i) * a n

theorem Cumulative.same_offset (ha : Cumulative x a) (h : Around x c) {k : ℕ} {n : ℤ}
    (hn : Aligned c k n) (i : ℕ) (hi : (i:ℤ) < 2^k) :
    partialRatio a (n+2^(k+1)) i = partialRatio a n i := by
  induction i with
  | zero => simp [partialRatio, ha.sq]
  | succ i ih =>
    have hl := ih (by omega)
    have hne : ¬ Aligned c k (n+i+1) := by
      intro he
      have hd : (2:ℤ)^k ∣ i+1 := by
        rw [show (i:ℤ)+1 = (n+i+1-c k)-(n-c k) by omega]; exact dvd_sub he hn
      have := Int.le_of_dvd (show (0:ℤ) < i+1 by omega) hd
      omega
    unfold partialRatio at hl ⊢
    rw [Nat.cast_succ,← add_assoc,← add_assoc,ha.next,ha.next,
      show n+2^(k+1)+↑i+1 = n+i+1+2^(k+1) by ring,h.outside_repeat hne,
      mul_right_comm,hl,mul_right_comm]

theorem Cumulative.both_offsets (ha : Cumulative x a) (h : Around x c) {k : ℕ} {n : ℤ}
    (hn : Aligned c (k+1) n) (i : ℕ) (hi : (i:ℤ) < 2^k) :
    a (n+2^k+i) * a (n+i) = -(a (n+2^(k+1)+2^k+i) * a (n+2^(k+1)+i)) := by
  have hl := hn.lower h (Nat.le_succ _)
  have hs := ha.same_offset h hl i hi
  have ht := ha.same_offset h hl.shift i hi
  have he := ha.opposite h hn
  unfold partialRatio at hs ht
  rw [show n+2^k+2^(k+1) = n+2^(k+1)+2^k by ring] at ht
  have aux (m : ℤ) : a (m+2^k+i) * a (m+i) =
      (a (m+2^k+i) * a (m+2^k)) * (a (m+i) * a m) * ratioAt a k m := by
    unfold ratioAt
    calc
      _ = (a (m+2^k+i) * a (m+i)) * (a m * a m) * (a (m+2^k) * a (m+2^k)) := by
        rw [ha.sq,ha.sq,mul_one,mul_one]
      _ = _ := by ring
  rw [aux n,aux (n+2^(k+1)),he,ht,hs,mul_neg,neg_neg]

/-- Both cumulative signs occur over every prescribed finite residue of the master argument. -/
theorem Cumulative.both_signs (ha : Cumulative x a) (h : Around x c) (k : ℕ) (r : ℤ)
    (b : Bool) : ∃ n, (2:ℤ)^k ∣ n-r ∧ a n = signZ b := by
  let m := c (k+1)
  have hn : Aligned c (k+1) m := by simp [Aligned,m]
  let i := ((r-m) % 2^k).toNat
  have hp : (0:ℤ) < 2^k := by positivity
  have hi : (i:ℤ) = (r-m) % 2^k := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  have hu : (i:ℤ) < 2^k := hi ▸ Int.emod_lt_of_pos _ hp
  have he := ha.both_offsets h hn i hu
  have hd : (2:ℤ)^k ∣ m + i - r := by
    rw [hi,Int.emod_def]
    exact ⟨-((r-m) / 2^k),by ring⟩
  have hs (q : ℤ) : (2:ℤ)^k ∣ m + 2^k*q + i - r := by
    rw [show m+2^k*q+i-r = (m+i-r)+2^k*q by ring]
    exact dvd_add hd (dvd_mul_right _ _)
  have hh (n : ℤ) : a n = signZ b ∨ a n = -signZ b := by
    have hz := sq_eq_one_iff.mp (show a n ^ 2 = 1 by rw [pow_two,ha.sq])
    cases b <;> simp [signZ] <;> omega
  by_contra! ht
  have h1 := (hh _).resolve_left (ht _ hd)
  have h2 := (hh _).resolve_left (ht _ (hs 1))
  have h3 := (hh _).resolve_left (ht _ (hs 2))
  have h4 := (hh _).resolve_left (ht _ (hs 3))
  rw [mul_one] at h2
  rw [pow_succ,show m+2^k*2+2^k = m+2^k*3 by ring,h1,h2,h3,h4,neg_mul_neg,signZ_sq] at he
  contradiction

end StrictStability.Reader
