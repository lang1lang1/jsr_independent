module

public import StrictStability.ReaderTypes

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {j : ℕ} {t u n : ℤ}
variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {r : References s}

structure Decoding (r : References s) (c : Center) : Prop where
  plane : Plane s c
  through : r.Through
  rules : Rules path

namespace Decoding

variable (h : Decoding r c)
include h

theorem pos (hn : OnX s j n) : (path n).1.2 = true := h.plane.positive h.through h.rules hn

theorem neg (hn : OnY s j n) : (path n).1.2 = false := by
  obtain ⟨m,hx,hy,_⟩ := h.plane.digits.spots j (j+1) 0 0 true
  have ha := axisX hx hy (by omega)
  have hh := h.plane.opposite ha hn
  unfold master at hh
  rw [h.pos ha] at hh
  grind

theorem pdir (j : ℕ) (t : ℤ) : dir s.x s.c j t = dir r.xy (lineAt true s.c s.b) j t := by
  apply dir_match s.ax r.ap (.refl _) h.through.1 _ t
  obtain ⟨u,hu⟩ := dir_choose s.ay (.refl _) (j+3) (dir r.yx (lineAt true s.b s.c) (j+1) 0)
  obtain ⟨m,hx,hy,_⟩ := h.plane.digits.spots j (j+3) 0 u true
  have ha := axisX hx hy (by omega)
  have he := h.pos ha
  have ht := h.rules.types m
  unfold typeA typeB typeC p q at ht
  rw [s.refX,s.refY,hx.read s.ax (.refl _),hy.read s.ay (.refl _),hu,r.refP,r.refQ,
    (hx.along ha.2.2 s.cy).read r.ap h.through.1,
    (hx.transverse (hy.near s.cy) s.cx).read r.aq h.through.2] at ht
  simpa [mulSign,he] using ht

theorem qdir (j : ℕ) (t : ℤ) : dir s.y s.b j t = dir r.yx (lineAt true s.b s.c) j t := by
  apply dir_match s.ay r.aq (.refl _) h.through.2 _ t
  obtain ⟨u,hu⟩ := dir_choose s.ax (.refl _) (j+3) (dir r.xy (lineAt true s.c s.b) (j+1) 0)
  obtain ⟨m,hx,hy,_⟩ := h.plane.digits.spots (j+3) j u 0 true
  have ha : OnY s j m := ⟨hy.near s.cy,hy.away s.cy,(hx.near s.cx).down s.cx (by omega)⟩
  have he := h.neg ha
  have ht := h.rules.types m
  unfold typeA typeB typeC p q at ht
  rw [s.refX,s.refY,hx.read s.ax (.refl _),hy.read s.ay (.refl _),hu,r.refP,r.refQ,
    (hy.along ha.2.2 s.cx).read r.aq h.through.2,
    (hy.transverse (hx.near s.cx) s.cy).read r.ap h.through.1] at ht
  simpa [mulSign,he] using ht

theorem onX (hn : OnX s j n) : typeA (path n) := by
  obtain ⟨t,ht⟩ := hn.1.spot s.cx hn.2.1
  refine ⟨h.pos hn,?_⟩
  rw [p,s.refX,r.refP,ht.read s.ax (.refl _),(ht.along hn.2.2 s.cy).read r.ap h.through.1,h.pdir]
  simp [mulSign]

theorem onY (hn : OnY s j n) : typeB (path n) := by
  obtain ⟨t,ht⟩ := hn.1.spot s.cy hn.2.1
  refine ⟨h.neg hn,?_⟩
  rw [q,s.refY,r.refQ,ht.read s.ay (.refl _),(ht.along hn.2.2 s.cx).read r.aq h.through.2,h.qdir]
  simp [mulSign]

theorem diag (hx : Spot s.c j t (s.X n)) (hy : Spot s.b j u (s.Y n)) :
    typeC (path n) ∧ firstSign (path n) (.inl 4) = Reader.hy (path n) := by
  rcases h.rules.legal n with ha | hb | hc
  · have he := ha.2
    rw [p,s.refX,r.refP,hx.read s.ax (.refl _),(hx.diagonal hy).read r.ap h.through.1,
      dir_flip r.ap h.through.1,h.pdir] at he
    simp [mulSign] at he
  · have he := hb.2
    rw [q,s.refY,r.refQ,hy.read s.ay (.refl _),(hy.diagonal hx).read r.aq h.through.2,
      dir_flip r.aq h.through.2,h.qdir] at he
    simp [mulSign] at he
  · exact hc

end Decoding
end StrictStability.Reader

