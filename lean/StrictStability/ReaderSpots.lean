module

public import StrictStability.ReaderConcurrent

@[expose] public section

namespace StrictStability.Reader
open Fold

/-- One of the two odd residues at layer `j`, expressed relative to the center. -/
def Spot (a : Center) (j : ℕ) (t u : ℤ) := (2:ℤ)^(j+2) ∣ u-(a (j+2)+2^j*(2*t+1))

def dir (x : Signs) (a : Center) (j : ℕ) (t : ℤ) := x (a (j+2)+2^j*(2*t+1))

variable {c a b : Center} {x : Signs} {j : ℕ} {t u v : ℤ}

theorem spot_point (hx : Around x c) (he : SameCenter c a) (j : ℕ) :
    ∃ k : ℤ, ∀ t, a (j+2)+2^j*(2*t+1) = point c j (k+t) := by
  obtain ⟨k,hk⟩ := Near.down (a := c) (fun _ _ h => hx.residue h) (Nat.le_succ (j+1)) (he (j+2))
  rw [pow_succ] at hk
  exact ⟨k,fun t => by unfold point; linear_combination hk⟩

theorem Spot.read (h : Spot a j t u) (hx : Around x c) (he : SameCenter c a) :
    x u = dir x a j t := by
  obtain ⟨k,hk⟩ := spot_point hx he j
  obtain ⟨q,hq⟩ := h
  rw [pow_succ,pow_succ,hk] at hq
  rw [dir,hk,show u = point c j (k+t+2*q) by unfold point at hq ⊢; linear_combination hq,
    hx.repeat]

theorem dir_flip (hx : Around x c) (he : SameCenter c a) (j : ℕ) (t : ℤ) :
    dir x a j (t+1) = !(dir x a j t) := by
  obtain ⟨k,hk⟩ := spot_point hx he j
  rw [dir,dir,hk,hk,← add_assoc]
  exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ (hx.flip _ _)

theorem dir_choose (hx : Around x c) (he : SameCenter c a) (j : ℕ) (b : Bool) :
    ∃ t, dir x a j t = b := by
  by_cases ht : dir x a j 0 = b
  · exact ⟨0,ht⟩
  · exact ⟨0+1,by rw [dir_flip hx he]; exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ ht⟩

theorem Spot.move (h : Spot a j t u) (hv : (2:ℤ)^(j+2) ∣ v-u) : Spot a j t v := by
  unfold Spot at *; simpa using dvd_add hv h

theorem Spot.near (h : Spot a j t u) (ha : Coherent a) : Near a u j := by
  apply Near.move (u := a (j+2)+2^j*(2*t+1)) _ ((pow_dvd_pow _ (by omega)).trans h)
  exact (show Near a (a (j+2)) j from ha (by omega)).move (by simp)

theorem Spot.along (h : Spot a j t u) (hv : Near b v (j+1)) (hb : Coherent b) :
    Spot (lineAt true a b) j t (u+2*v) := by
  have hd : (2:ℤ)^(j+1) ∣ v-b (j+2) := hv.sub (hb (Nat.le_succ _) : Near b (b (j+2)) (j+1))
  simp only [Spot,lineAt,line,↓reduceIte]
  convert dvd_add h (show (2:ℤ)^(j+2) ∣ 2*(v-b (j+2)) by rw [pow_succ']; exact mul_dvd_mul_left _ hd) using 1
  ring

theorem Spot.diagonal {p : ℤ} (h : Spot a j t u) (hv : Spot b j p v) :
    Spot (lineAt true a b) j (t+1) (u+2*v) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := hv
  rw [pow_succ,pow_succ] at hm hn
  refine ⟨m+2*n+p,?_⟩
  simp only [lineAt,line,↓reduceIte,pow_succ]
  linear_combination hm + 2*hn

theorem Spot.transverse (h : Spot a j t u) (hv : Near b v (j+3)) (ha : Coherent a) :
    Spot (lineAt true b a) (j+1) t (v+2*u) := by
  have hd : (2:ℤ)^(j+2) ∣ u-(a (j+3)+2^j*(2*t+1)) := by
    convert dvd_sub h (ha (Nat.le_succ (j+2))) using 1; ring
  simp only [Spot,lineAt,line,↓reduceIte]
  convert dvd_add hv (show (2:ℤ)^(j+3) ∣ 2*(u-(a (j+3)+2^j*(2*t+1))) by
    rw [pow_succ']; exact mul_dvd_mul_left _ hd) using 1
  ring

end StrictStability.Reader
