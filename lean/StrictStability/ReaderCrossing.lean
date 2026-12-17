module

public import StrictStability.ReaderReferences

@[expose] public section

namespace StrictStability.Reader
open Fold

/-- The two possible normals in each of the horizontal and vertical pairs. -/
def line (i : Bool) (x y : ℤ) := if i then x+2*y else x

def lineAt (i : Bool) (a b : Center) : Center := fun j => line i (a j) (b j)

theorem line_congr {i : Bool} {x y u v z : ℤ} (hx : z ∣ x-u) (hy : z ∣ y-v) :
    z ∣ line i x y - line i u v := by
  cases i
  · exact hx
  · change z ∣ x+2*y-(u+2*v)
    rw [add_sub_add_comm,← mul_sub]; exact dvd_add hx (dvd_mul_of_dvd_right hy _)

theorem line_coherent {a b : Center} (ha : Coherent a) (hb : Coherent b) (i : Bool) :
    Coherent (lineAt i a b) := fun _ _ hk => line_congr (ha hk) (hb hk)

variable {a b c : Center} {x : Signs} {i : Bool} {j : ℕ}

theorem Near.line {u v : ℤ} (hu : Near a u j) (hv : Near b v j) (i : Bool) :
    Near (lineAt i a b) (Reader.line i u v) j := line_congr hu hv

def shiftLine (j : ℕ) (z : ℤ) (p : ℤ) := z+2^j*(2*p+1)

theorem line_flip (hx : Around x c) (he : SameCenter c (lineAt i a b)) (j : ℕ) (t : Bool) :
    ∃ p : ℤ, ∀ q u v : ℤ,
      (2:ℤ)^(j+2) ∣ u - shiftLine j (a (j+1)) p →
      (2:ℤ)^(j+2) ∣ v - shiftLine j (b (j+1)) q → x (line i u v) = t := by
  obtain ⟨m,hm⟩ := he (j+1)
  unfold lineAt at hm
  rw [pow_succ] at hm
  obtain ⟨r,hr⟩ : ∃ r, x (point c j r) = t := by
    have ht := hx.flip j 0
    exact (by decide : ∀ u v t : Bool, u ≠ v → u = t ∨ v = t) _ _ t ht |>.elim
      (fun h => ⟨0,h⟩) (fun h => ⟨0+1,h⟩)
  refine ⟨r-m-(if i then 1 else 0),fun q u v hu hv => ?_⟩
  obtain ⟨p,hp⟩ := hu
  obtain ⟨l,hl⟩ := hv
  rw [pow_succ,pow_succ] at hp hl
  have hhit : ∃ w, line i u v = point c j (r+2*w) := by
    unfold shiftLine at hp hl
    cases i
    · refine ⟨p,?_⟩
      simp only [line, Bool.false_eq_true, ↓reduceIte, sub_zero, point] at hm hp ⊢
      linear_combination hp + hm
    · refine ⟨p+2*l+q,?_⟩
      simp only [line, ↓reduceIte, point] at hm hp ⊢
      linear_combination hp + 2*hl + hm
  obtain ⟨w,hw⟩ := hhit
  rw [hw,hx.repeat,hr]

variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path}

theorem crossing_signs (hd : Digits s) (ha : Coherent a) (hb : Coherent b)
    {y : Signs} {e : Center} {l : Bool}
    (hx : Around x c) (hy : Around y e)
    (he : SameCenter c (lineAt i a b)) (hf : SameCenter e (lineAt l b a))
    (j : ℕ) (t w z : Bool) :
    ∃ n, InBox s a b j n ∧ cumulative path n = signZ z ∧
      x (line i (s.X n) (s.Y n)) = t ∧ y (line l (s.Y n) (s.X n)) = w := by
  obtain ⟨p,hp⟩ := line_flip hx he j t
  obtain ⟨q,hq⟩ := line_flip hy hf j w
  obtain ⟨n,hn,hu,hv⟩ := hd.choose (j+2) (shiftLine j (a (j+1)) p) (shiftLine j (b (j+1)) q) z
  have near {a : Center} (h : Coherent a) (u p : ℤ) (he : (2:ℤ)^(j+2) ∣ u-shiftLine j (a (j+1)) p) :
      Near a u j := by
    have hw : Near a (a (j+1)) j := h (Nat.le_succ _)
    apply Near.move (u := shiftLine j (a (j+1)) p) _ ((pow_dvd_pow _ (by omega)).trans he)
    exact hw.move (by simp [shiftLine])
  exact ⟨n,⟨near ha _ _ hu,near hb _ _ hv⟩,hn,hp _ _ _ hu hv,hq _ _ _ hv hu⟩

end StrictStability.Reader
