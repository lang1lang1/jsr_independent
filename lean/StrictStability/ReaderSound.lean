module

public import StrictStability.ReaderAdjust
public import StrictStability.ReaderBridge

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {j k : ℕ} {t u n : ℤ}
variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {r : References s}

namespace Decoding
variable (h : Decoding r c)
include h

theorem child (hx : Spot s.c j t (s.X n)) (hy : Spot s.b k u (s.Y n)) (hk : j < k)
    (hy' : dir s.y s.b k u = true) (hf : r.yn (s.Y n+2*n) = false) : s.tested childTest j k := by
  apply h.test hx hy hk
  rw [childTest,s.refY,hy.read s.ay (.refl _),hy',r.refF,hf,h.pos (axisX hx hy hk)]
  decide

theorem even (j : ℕ) (hj : 0 < j) : s.tested childTest j (2*j) := by
  obtain ⟨u,hu⟩ := dir_choose s.ay (.refl _) (2*j) true
  obtain ⟨n,hx,hy,_⟩ := h.plane.digits.spots j (2*j) 0 u true
  obtain ⟨hn,he⟩ := h.plane.on_axis (.inl (axisX hx hy (by omega)))
  obtain ⟨t,ht⟩ := Near.spot hn (fun _ _ h' => h.plane.fold.residue h') he
  apply h.child hx hy (by omega) hu
  rw [(hy.diagonal ht).read r.af h.fifth_center,h.fdir,dir_flip s.ay (.refl _),hu]
  rfl

theorem odd (j : ℕ) : s.tested childTest j (2*j+1) := by
  obtain ⟨u,hu⟩ := dir_choose s.ay (.refl _) (2*j+1) true
  obtain ⟨n,hx,hy,hs⟩ := h.plane.digits.spots j (2*j+1) 0 u true
  obtain ⟨hn,he⟩ := h.plane.on_axis (.inl (axisX hx hy (by omega)))
  have hc : Coherent c := fun _ _ h' => h.plane.fold.residue h'
  obtain ⟨t,ht⟩ := Near.spot hn hc he
  obtain ⟨w,hw,hf⟩ := sign_target r.af h.fifth_center (line_coherent s.cy hc true)
    (ht.sum_deep hy s.cy) false
  obtain ⟨m,hm,hm',he'⟩ := h.plane.digits.adjust hs hw
  exact h.child (hx.move ((pow_dvd_pow _ (by omega)).trans hm)) (hy.move hm') (by omega) hu (hf _ he')

end Decoding

/-- Every admissible path obeying the finite reference rules has the paired
master layers, with comparison edges for all successor and child tests. -/
theorem sound_geometry (d : ℕ) : SoundGeometry d := by
  intro path hp ha hb ht s hX hY
  obtain ⟨c,hc⟩ := (around_iff _).mp (master_folds hp)
  obtain ⟨r⟩ := references hp s hX hY
  have hw : Rules path := ⟨ha,hb,ht⟩
  have h : Decoding r c := ⟨plane r hp hX hY hw.types hc,r.concurrent hp hX hY hw.types hc,hw⟩
  exact ⟨paired c,hc.paired_compatible,h.dense,h.root hp.1 hX hY,h.cases,h.one,h.two_or_tail,h.even,h.odd⟩

end StrictStability.Reader
