module

public import StrictStability.ReaderFifth

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {a b c : Center} {j k : ℕ} {t u v n : ℤ}
variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {r : References s}

theorem cancel_line (ha : Coherent a) (hb : Coherent b) (hx : Near a u j)
    (hne : ¬ Near a u (j+1)) (hs : Near (lineAt true b a) (v+2*u) (j+2)) :
    Near b v (j+1) ∧ ¬ Near b v (j+2) := by
  have h₁ := hs.down (line_coherent hb ha _) (Nat.le_succ _)
  simp only [Near,lineAt,line,↓reduceIte] at hs h₁
  constructor
  · have hd := hx.sub (ha (Nat.le_succ j) : Near a (a (j+1)) j)
    have he : (2:ℤ)^(j+1) ∣ 2*(u-a (j+1)) := by rw [pow_succ']; exact mul_dvd_mul_left _ hd
    unfold Near; convert dvd_sub h₁ he using 1; ring
  · intro hv
    apply hne
    apply Near.move (u := a (j+2)) (ha (Nat.le_succ _))
    have he : (2:ℤ)^(j+2) ∣ 2*(u-a (j+2)) := by convert dvd_sub hs hv using 1; ring
    rw [pow_succ'] at he
    exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp he

namespace Decoding
variable (h : Decoding r c)
include h

theorem test (hx : Spot s.c j t (s.X n)) (hy : Spot s.b k u (s.Y n)) (hk : j < k)
    {test : RawEdge d → Prop} (he : test (path n)) : s.tested test j k :=
  ⟨n,h.onX (axisX hx hy hk),hx.point_eq s.ax,hy.point_eq s.ay,he⟩

theorem one (j : ℕ) : s.tested neighborTest j (j+1) := by
  let a := lineAt true s.b s.c
  obtain ⟨t,ht⟩ := dir_choose r.aq h.through.2 (j+2) (!(dir s.x s.c j 0))
  let x := s.c (j+2)+2^j*(2*0+1)
  let w := a (j+4)+2^(j+2)*(2*t+1)
  obtain ⟨n,_,hh,hi⟩ := h.plane.digits.choose (j+4) x (w-2*x) true
  have hx : Spot s.c j 0 (s.X n) := (pow_dvd_pow _ (by omega)).trans hh
  have hw : Spot a (j+2) t (s.Y n+2*s.X n) := by
    change (2:ℤ)^(j+4) ∣ s.Y n+2*s.X n-w
    convert dvd_add hi (dvd_mul_of_dvd_right hh 2) using 1; ring
  obtain ⟨hy,hn⟩ := cancel_line s.cx s.cy (hx.near s.cx) (hx.away s.cx)
    (hw.near (line_coherent s.cy s.cx _))
  obtain ⟨u,hu⟩ := hy.spot s.cy hn
  apply h.test hx hu (by omega)
  rw [neighborTest,r.refQ,s.refX,hx.read s.ax (.refl _),hw.read r.aq h.through.2,ht]
  simp

theorem two_or_tail (j : ℕ) : s.tested neighborTest j (j+2) ∨
    ∀ k, j+3 ≤ k → s.tested neighborTest j k := by
  by_cases he : dir r.yx (lineAt true s.b s.c) (j+1) 0 = dir s.x s.c j 0
  · left
    obtain ⟨n,hx,hy,_⟩ := h.plane.digits.spots j (j+2) 0 0 true
    apply h.test hx hy (by omega)
    rw [neighborTest,r.refQ,s.refX,hx.read s.ax (.refl _),
      (hx.cross hy s.cx s.cy).read r.aq h.through.2,dir_flip r.aq h.through.2,he]
    simp
  · right
    intro k hk
    obtain ⟨n,hx,hy,_⟩ := h.plane.digits.spots j k 0 0 true
    apply h.test hx hy (by omega)
    rw [neighborTest,r.refQ,s.refX,hx.read s.ax (.refl _),
      (hx.transverse ((hy.near s.cy).down s.cy hk) s.cx).read r.aq h.through.2]
    exact he

end Decoding
end StrictStability.Reader
