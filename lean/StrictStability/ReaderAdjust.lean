module

public import StrictStability.ReaderNeighbors

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {a b c : Center} {j k : ℕ} {t u v n : ℤ}
variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {r : References s}

theorem Spot.sum_deep (hx : Spot a j t u) (hy : Spot b (j+1) v n)
    (hb : Coherent b) : Near (lineAt true b a) (n+2*u) (j+2) := by
  have hd := (pow_dvd_pow (2:ℤ) (Nat.le_succ (j+2))).trans hy
  have he := dvd_add hd (hb (Nat.le_succ (j+2)))
  obtain ⟨l,hl⟩ := he
  obtain ⟨m,hm⟩ := hx
  refine ⟨l+2*m+v+t+1,?_⟩
  simp only [lineAt,line,↓reduceIte,pow_succ] at hl hm ⊢
  linear_combination hl + 2*hm

theorem sign_target {x : Signs} (hx : Around x c) (ha : SameCenter c a) (hc : Coherent a)
    (hn : Near a n (j+1)) (z : Bool) :
    ∃ w : ℤ, (2:ℤ)^(j+2) ∣ w-n ∧ ∀ v, (2:ℤ)^(j+4) ∣ v-w → x v = z := by
  have aux (k : ℕ) (hk : k ≤ j+2) (ho : ∀ t, (2:ℤ)^(j+2) ∣ (a (k+2)+2^k*(2*t+1))-n) :
      ∃ w : ℤ, (2:ℤ)^(j+2) ∣ w-n ∧ ∀ v, (2:ℤ)^(j+4) ∣ v-w → x v = z := by
    obtain ⟨t,ht⟩ := dir_choose hx ha k z
    refine ⟨_,ho t,fun v hv => ?_⟩
    have hs : Spot a k t v := (pow_dvd_pow _ (by omega)).trans hv
    exact (hs.read hx ha).trans ht
  by_cases hh : Near a n (j+2)
  · apply aux (j+2) (by omega)
    intro t
    apply Near.sub _ hh
    exact (show Near a (a (j+2+2)) (j+2) from hc (by omega)).move (by simp)
  · apply aux (j+1) (by omega)
    intro t
    have hs : Spot a (j+1) t (a (j+1+2)+2^(j+1)*(2*t+1)) := by simp [Spot]
    exact near_difference (hs.near hc) hn (hs.away hc) hh hc

/-- Keeping the low digits of both coordinates and the cumulative sign fixes
more time digits than are needed to prescribe the fifth reference sign. -/
theorem Digits.adjust (hd : Digits s) (hn : cumulative path n = signZ true)
    (hw : (2:ℤ)^(k+2) ∣ v-(s.Y n+2*n)) : ∃ m,
    (2:ℤ)^(k+2) ∣ s.X m-s.X n ∧ (2:ℤ)^(k+2) ∣ s.Y m-s.Y n ∧
    (2:ℤ)^(k+4) ∣ s.Y m+2*m-v := by
  obtain ⟨m,hm,hx,hy⟩ := hd.choose (k+4) (s.X n) (v-2*n) true
  have hu := (pow_dvd_pow (2:ℤ) (show k+2 ≤ k+4 by omega)).trans hx
  have hv : (2:ℤ)^(k+2) ∣ s.Y m-s.Y n := by
    convert dvd_add ((pow_dvd_pow _ (by omega)).trans hy) hw using 1; ring
  have ht := hd.recover (k+2) m n (hm.trans hn.symm) hu hv
  have hl : (2:ℤ)^(k+4) ∣ m-n := by
    rw [show (4:ℤ) = 2^2 by decide,← pow_mul] at ht
    exact (pow_dvd_pow _ (by omega)).trans ht
  refine ⟨m,hu,hv,?_⟩
  convert dvd_add hy (dvd_mul_of_dvd_right hl 2) using 1; ring

end StrictStability.Reader

