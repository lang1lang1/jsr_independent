module

public import StrictStability.ReaderOpposite

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {a b c : Center} {x : Signs} {j k : ℕ} {t u v n m : ℤ}

theorem Near.spot (h : Near a u j) (ha : Coherent a) (hn : ¬ Near a u (j+1)) :
    ∃ t, Spot a j t u := by
  obtain ⟨p,hp⟩ := h.sub (ha (show j ≤ j+2 by omega) : Near a (a (j+2)) j)
  have hodd : ¬ 2 ∣ p := by
    intro he
    apply hn
    exact (show Near a (a (j+2)) (j+1) from ha (by omega)).move (by
      rw [hp,pow_succ]; exact mul_dvd_mul_left _ he)
  refine ⟨p/2,0,?_⟩
  rw [mul_zero,show 2*(p/2)+1 = p by omega]; omega

theorem Spot.point_eq (h : Spot c j t u) (hx : Around x c) : ∃ k, u = point c j k := by
  obtain ⟨k,hk⟩ := spot_point hx (.refl _) j
  obtain ⟨p,hp⟩ := h
  rw [pow_succ,pow_succ,hk] at hp
  exact ⟨k+t+2*p,by unfold point at hp ⊢; linear_combination hp⟩

theorem Spot.cross {p : ℤ} (h : Spot a j t u) (hv : Spot b (j+2) p v)
    (ha : Coherent a) (hb : Coherent b) :
    Spot (lineAt true b a) (j+1) (t+1) (v+2*u) := by
  have hd : (2:ℤ)^(j+2) ∣ u-(a (j+3)+2^j*(2*t+1)) := by
    convert dvd_sub h (ha (Nat.le_succ (j+2))) using 1; ring
  have he : (2:ℤ)^(j+3) ∣ v-(b (j+3)+2^(j+2)*(2*p+1)) := by
    convert dvd_add ((pow_dvd_pow _ (Nat.le_succ (j+3))).trans hv) (hb (Nat.le_succ (j+3))) using 1; ring
  obtain ⟨q,hq⟩ := hd
  obtain ⟨r,hr⟩ := he
  refine ⟨r+q+p,?_⟩
  simp only [lineAt,line,↓reduceIte,pow_succ] at hq hr ⊢
  linear_combination 2*hq+hr

theorem dir_match {y : Signs} {e : Center} (hx : Around x c) (hy : Around y e)
    (ha : SameCenter c a) (hb : SameCenter e b) (h : dir x a j 0 = dir y b j 0) (t : ℤ) :
    dir x a j t = dir y b j t := by
  induction t using Int.induction_on with
  | zero => exact h
  | succ n ih => rw [dir_flip hx ha,dir_flip hy hb,ih]
  | pred n ih =>
    have h₁ := dir_flip hx ha j (-↑n-1)
    have h₂ := dir_flip hy hb j (-↑n-1)
    rw [sub_add_cancel] at h₁ h₂
    grind

variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {r : References s}

theorem Samples.cx (s : Samples path) : Coherent s.c := fun _ _ h => s.ax.residue h
theorem Samples.cy (s : Samples path) : Coherent s.b := fun _ _ h => s.ay.residue h

theorem axisX (hx : Spot s.c j t (s.X n)) (hy : Spot s.b k u (s.Y n)) (hk : j < k) :
    OnX s j n := ⟨hx.near s.cx,hx.away s.cx,(hy.near s.cy).down s.cy hk⟩

structure Rules (path : ℤ → RawEdge d) : Prop where
  A : ∀ n, (src (path n)).1 = 1 → typeA (path n)
  B : ∀ n, (src (path n)).1 = 3 → typeB (path n)
  legal : ∀ n, typeA (path n) ∨ typeB (path n) ∨
      (typeC (path n) ∧ firstSign (path n) (.inl 4) = hy (path n))

theorem Rules.types (h : Rules path) (n : ℤ) : typeA (path n) ∨ typeB (path n) ∨ typeC (path n) :=
  (h.legal n).imp_right (Or.imp_right And.left)

theorem Plane.positive (hp : Plane s c) (hr : r.Through) (ht : Rules path) (h : OnX s j n) :
    master path n = true := by
  let q' := dir r.yx (lineAt true s.b s.c) (j+1) 0
  obtain ⟨t,ht₁⟩ := dir_choose s.ay (.refl _) (j+2) q'
  obtain ⟨u,ht₂⟩ := dir_choose s.ay (.refl _) (j+3) (!q')
  obtain ⟨m,hx,hy,_⟩ := hp.digits.spots j (j+2) 0 t true
  obtain ⟨l,hx',hy',_⟩ := hp.digits.spots j (j+3) 0 u true
  have e₁ := hp.sameX h (axisX hx hy (by omega))
  have e₂ := hp.sameX h (axisX hx' hy' (by omega))
  have a₁ := ht.types m
  have a₂ := ht.types l
  unfold master at e₁ e₂ ⊢
  unfold typeA typeB typeC q at a₁ a₂
  rw [s.refX,s.refY,hx.read s.ax (.refl _),hy.read s.ay (.refl _),ht₁,r.refQ,
    (hx.cross hy s.cx s.cy).read r.aq hr.2,dir_flip r.aq hr.2] at a₁
  rw [s.refX,s.refY,hx'.read s.ax (.refl _),hy'.read s.ay (.refl _),ht₂,r.refQ,
    (hx'.transverse (hy'.near s.cy) s.cx).read r.aq hr.2] at a₂
  unfold q' mulSign at a₁ a₂
  cases hq : dir r.yx (lineAt true s.b s.c) (j+1) 0 <;> simp [hq] at a₁ a₂ <;> grind

end StrictStability.Reader
