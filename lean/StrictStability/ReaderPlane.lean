module

public import StrictStability.ReaderAxisSign

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F G : ℤ → ℤ} {j : ℕ} {n m : ℤ}

/-- Every point on a single axis has even master valuation. -/
theorem non_diagonal (ha : Cumulative x a) (hc : Around x c)
    (hb : Basis c a (residual F) (residual G)) (hn : Aligned c (2*j) n)
    (hm : Aligned c (2*j+2) m) (hxy : ¬ (2:ℤ)^(j+1) ∣ (F n-F m)+(G n-G m)) :
    ¬ Aligned c (2*j+1) n := by
  intro he
  have hm' := hm.lower hc (show 2*j+1 ≤ 2*j+2 by omega)
  have hd : (2:ℤ)^(2*j) ∣ n-m := by
    rw [show n-m = n-c (2*j)-(m-c (2*j)) by omega]
    exact dvd_sub hn (hm'.lower hc (Nat.le_succ _))
  have ht : (2:ℤ)^(j+1) ∣ 4*(n-m) := by
    rw [pow_succ']; exact mul_dvd_mul (by decide) ((pow_dvd_pow _ (by omega)).trans hd)
  have hs : (2:ℤ)^(j+1) ∣ sumCoord (residual F) (residual G) n - sumCoord (residual F) (residual G) m := by
    apply blocks_congr _ he hm'
    intro r hr
    have hh := dvd_mul_of_dvd_left (sum_even ha hc hb j r hr) (a r)
    rw [jump,mul_assoc,ha.sq,mul_one] at hh
    exact hh
  apply hxy
  unfold sumCoord residual at hs
  convert dvd_add hs ht using 1; ring

variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path}

structure Plane (s : Samples path) (c : Center) : Prop where
  fold : Around (master path) c
  cumulative : Cumulative (master path) (Reader.cumulative path)
  ax : Axis (Reader.cumulative path) (residual s.X)
  ay : Axis (Reader.cumulative path) (residual s.Y)
  basis : Basis c (Reader.cumulative path) (residual s.X) (residual s.Y)
  aligned : ∀ j n, Aligned c (2*j) n ↔ InBox s s.c s.b j n
  digits : Digits s

theorem plane (r : References s) (h : Admissible src dst emit path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1)
    (ht : ∀ n, typeA (path n) ∨ typeB (path n) ∨ typeC (path n))
    (hc : Around (master path) c) : Plane s c := by
  obtain ⟨hu,hv⟩ := r.at_origin h hX hY ht hc
  have ha := path_cumulative h.1
  have hx := path_axis h.1 deltaX hX (by decide)
  have hy := path_axis h.1 deltaY hY (by decide)
  refine ⟨hc,ha,hx,hy,fun j n hn => ha.rows hc hx hy (start_rows h.1 s hX hY) j n
    (hn.lower hc (Nat.le_succ _)),fun j n => ?_,path_digits h s hX hY⟩
  rw [Aligned,pow_mul,show (2:ℤ)^2 = 4 by decide]
  refine (origin_iff h s hX hY hc j n).trans ⟨fun ⟨a,b⟩ => ⟨Near.change a hu,Near.change b hv⟩,
    fun ⟨a,b⟩ => ⟨a.change hu.symm,b.change hv.symm⟩⟩

def OnX (s : Samples path) (j : ℕ) (n : ℤ) :=
  Near s.c (s.X n) j ∧ ¬ Near s.c (s.X n) (j+1) ∧ Near s.b (s.Y n) (j+1)

def OnY (s : Samples path) (j : ℕ) (n : ℤ) :=
  Near s.b (s.Y n) j ∧ ¬ Near s.b (s.Y n) (j+1) ∧ Near s.c (s.X n) (j+1)

theorem Plane.on_axis (h : Plane s c) (hn : OnX s j n ∨ OnY s j n) :
    Aligned c (2*j) n ∧ ¬ Aligned c (2*j+1) n := by
  have h0 : Aligned c (2*j) n := by
    apply (h.aligned j n).mpr
    rcases hn with ⟨hx,_,hy⟩ | ⟨hy,_,hx⟩
    · exact ⟨hx,hy.down (fun _ _ h => s.ay.residue h) (by omega)⟩
    · exact ⟨hx.down (fun _ _ h => s.ax.residue h) (by omega),hy⟩
  let m := c (2*j+2)
  have hm : Aligned c (2*j+2) m := by simp [Aligned,m]
  have hbox := (h.aligned (j+1) m).mp hm
  refine ⟨h0, non_diagonal h.cumulative h.fold h.basis h0 hm ?_⟩
  intro hs
  rcases hn with ⟨_,hne,hy⟩ | ⟨_,hne,hx⟩
  · apply hne; exact hbox.1.move (by simpa using dvd_sub hs (hy.sub hbox.2))
  · apply hne; exact hbox.2.move (by simpa using dvd_sub hs (hx.sub hbox.1))

end StrictStability.Reader
