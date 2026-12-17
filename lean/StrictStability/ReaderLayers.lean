module

public import StrictStability.ReaderClassify

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {j : ℕ} {t u n : ℤ}
variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {r : References s}

theorem parity_spot (h : Around x c) (j : ℕ) (k : ℤ) :
    ∃ t, ∀ u, Spot c j t u → ∃ p, u = point c j (k+2*p) := by
  obtain ⟨l,hl⟩ := spot_point h (.refl _) j
  refine ⟨k-l,fun u hu => ?_⟩
  obtain ⟨p,hp⟩ := hu
  rw [pow_succ,pow_succ,hl] at hp
  exact ⟨p,by unfold point at hp ⊢; linear_combination hp⟩

theorem Plane.diag_time (h : Plane s c) (hx : Spot s.c j t (s.X n)) (hy : Spot s.b j u (s.Y n)) :
    Aligned c (2*j+1) n ∧ ¬ Aligned c (2*j+2) n := by
  let m := c (2*j+2)
  have hm : Aligned c (2*j+2) m := by simp [Aligned,m]
  have hb := (h.aligned (j+1) m).mp hm
  have hn := (h.aligned j n).mpr ⟨hx.near s.cx,hy.near s.cy⟩
  refine ⟨?_,fun he => hx.away s.cx ((h.aligned (j+1) n).mp he).1⟩
  apply Near.move (u := m) (hm.lower h.fold (Nat.le_succ _))
  apply axis_even h.cumulative h.fold h.basis (hm.lower h.fold (by omega)) hn
  have hd {a : Center} {z w b : ℤ} (ha : Coherent a) (hz : Spot a j b z) (hw : Near a w (j+1)) :
      (2:ℤ)^(j+1) ∣ z-w-2^j := by
    have hh := hw.sub (ha (Nat.le_succ _) : Near a (a (j+2)) (j+1))
    have hl : (2:ℤ)^(j+1) ∣ 2^j*(2*b) := by rw [pow_succ]; exact ⟨b,by ring⟩
    convert dvd_add (dvd_sub ((pow_dvd_pow _ (Nat.le_succ (j+1))).trans hz) hh) hl using 1; ring
  have he : (2:ℤ)^(j+1) ∣ 2^j+2^j := by rw [← mul_two,pow_succ]
  convert dvd_add (dvd_add (hd s.cx hx hb.1) (hd s.cy hy hb.2)) he using 1; ring

namespace Decoding
variable (h : Decoding r c)
include h

theorem dense : s.DenseC := by
  intro j k l
  obtain ⟨t,ht⟩ := parity_spot s.ax j k
  obtain ⟨u,hu⟩ := parity_spot s.ay j l
  obtain ⟨n,hx,hy,_⟩ := h.plane.digits.spots j j t u true
  obtain ⟨p,hp⟩ := ht _ hx
  obtain ⟨q,hq⟩ := hu _ hy
  exact ⟨n,p,q,(h.diag hx hy).1,hp,hq⟩

theorem cases (n : ℤ) (j : ℕ) (hl : layerAt (paired c) n = some j) :
    (typeA (path n) ∧ s.AtX n j) ∨ (typeB (path n) ∧ s.AtY n j) ∨ (typeC (path n) ∧ s.AtX n j) := by
  have he (k : ℕ) : k ≤ j ↔ InBox s s.c s.b k n := by
    rw [← h.plane.aligned,Aligned,pow_mul,show (2:ℤ)^2 = 4 by decide]
    exact h.plane.fold.paired_compatible.layer_iff hl k
  obtain ⟨hx,hy⟩ := (he j).mp le_rfl
  by_cases h₁ : Near s.c (s.X n) (j+1)
  · have h₂ : ¬ Near s.b (s.Y n) (j+1) := fun h₂ => Nat.not_succ_le_self j ((he _).mpr ⟨h₁,h₂⟩)
    obtain ⟨u,hu⟩ := hy.spot s.cy h₂
    exact .inr (.inl ⟨h.onY ⟨hy,h₂,h₁⟩,hu.point_eq s.ay⟩)
  obtain ⟨t,ht⟩ := hx.spot s.cx h₁
  by_cases h₂ : Near s.b (s.Y n) (j+1)
  · exact .inl ⟨h.onX ⟨hx,h₁,h₂⟩,ht.point_eq s.ax⟩
  obtain ⟨u,hu⟩ := hy.spot s.cy h₂
  exact .inr (.inr ⟨(h.diag ht hu).1,ht.point_eq s.ax⟩)

end Decoding
end StrictStability.Reader

