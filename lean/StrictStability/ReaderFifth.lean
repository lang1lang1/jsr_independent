module

public import StrictStability.ReaderLayers

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {j : ℕ} {t u n : ℤ}
variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {r : References s}

namespace Decoding
variable (h : Decoding r c)
include h

theorem root (hj : Joins src dst path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) :
    ∃ n, typeC (path n) ∧ (path n).1.1.1 = 2 ∧ s.AtX n 0 := by
  obtain ⟨m,hx,hy,_⟩ := h.plane.digits.spots 0 0 0 0 true
  have ht := (h.diag hx hy).1
  refine ⟨m,ht,?_,hx.point_eq s.ax⟩
  have h1 : (path m).1.1.1 ≠ 1 := fun he => Bool.noConfusion ((h.rules.A m he).2.symm.trans ht.1)
  have h3 : (path m).1.1.1 ≠ 3 := fun he => Bool.noConfusion ((h.rules.B m he).2.symm.trans ht.2.1)
  have h0 : (path m).1.1.1 ≠ 0 := by
    intro he
    have ha := h.rules.A (m+1) (by rw [← hj]; change (path m).1.1.1+1 = 1; rw [he]; decide)
    have hx' := hx.away s.cx
    have hy' := hy.away s.cy
    have hv := hX m
    have hw := hY m
    simp [deltaX,deltaY,he] at hv hw
    have hb : OnY s 0 (m+1) := by
      simp [OnY,Near] at hx' hy' ⊢
      split at hv <;> omega
    exact Bool.noConfusion (ha.1.symm.trans (h.neg hb))
  exact (by decide : ∀ a : Phase, a ≠ 0 → a ≠ 1 → a ≠ 3 → a = 2) _ h0 h1 h3

theorem fifth_center : SameCenter r.fcenter (lineAt true s.b c) := by
  have hc : Coherent c := fun _ _ h' => h.plane.fold.residue h'
  by_contra he
  obtain ⟨j,hj⟩ := r.af.constant_near (line_coherent s.cy hc true) he
  have aux (v : Bool) : ∃ n, Near (lineAt true s.b c) (s.Y n+2*n) j ∧ r.yn (s.Y n+2*n) = v := by
    obtain ⟨t,ht⟩ := dir_choose s.ay (.refl _) j v
    obtain ⟨n,hx,hy,_⟩ := h.plane.digits.spots j j 0 t true
    have hn : Near c n j := (h.plane.diag_time hx hy).1.lower h.plane.fold (by omega)
    refine ⟨n,(hy.near s.cy).line hn true,?_⟩
    rw [← r.refF,(h.diag hx hy).2,s.refY,hy.read s.ay (.refl _),ht]
  obtain ⟨n,hn,hen⟩ := aux true
  obtain ⟨m,hm,hem⟩ := aux false
  exact Bool.noConfusion (hen.symm.trans ((hj _ _ hn hm).trans hem))

theorem fdir (j : ℕ) (t : ℤ) : dir r.yn (lineAt true s.b c) j t = dir s.y s.b j t := by
  obtain ⟨n,hx,hy,_⟩ := h.plane.digits.spots j j 0 t true
  have hn : Near c n (j+1) := (h.plane.diag_time hx hy).1.lower h.plane.fold (by omega)
  have hf := hy.along hn (fun _ _ h' => h.plane.fold.residue h')
  rw [← hf.read r.af h.fifth_center,← r.refF,(h.diag hx hy).2,s.refY,hy.read s.ay (.refl _)]

end Decoding
end StrictStability.Reader

