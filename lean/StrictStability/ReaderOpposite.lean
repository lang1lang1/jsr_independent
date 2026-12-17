module

public import StrictStability.ReaderPlane

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {j : ℕ} {n m : ℤ}

theorem Around.sign_congr (h : Around x c) (hn : Aligned c j n) (hm : Aligned c j m)
    (hn' : ¬ Aligned c (j+1) n) (hm' : ¬ Aligned c (j+1) m) (he : x n = x m) :
    (2:ℤ)^(j+2) ∣ m-n := by
  obtain ⟨p,hp⟩ := prev_grid h hn hn'
  obtain ⟨q,hq⟩ := prev_grid h hm hm'
  have hp' : n = point c j p := by rw [pow_succ] at hp; unfold point; linear_combination hp
  have hq' : m = point c j q := by rw [pow_succ] at hq; unfold point; linear_combination hq
  rw [hp',hq'] at he ⊢
  by_cases hd : 2 ∣ q-p
  · obtain ⟨t,ht⟩ := hd
    refine ⟨t,?_⟩
    rw [pow_succ,pow_succ]; unfold point
    linear_combination 2*(2:ℤ)^j*ht
  · have hh : q = p+1+2*((q-p)/2) := by omega
    rw [hh,h.repeat] at he
    exact (h.flip j p he).elim

variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path}

theorem Plane.sameX (h : Plane s c) (hn : OnX s j n) (hm : OnX s j m) :
    master path n = master path m := by
  obtain ⟨hn₁,hn₂⟩ := h.on_axis (.inl hn)
  obtain ⟨hm₁,_⟩ := h.on_axis (.inl hm)
  have hd := axis_same h.cumulative h.fold h.ax h.basis hn₁ hm₁
    (near_difference hm.1 hn.1 hm.2.1 hn.2.1 (fun _ _ h => s.ax.residue h)) (hm.2.2.sub hn.2.2)
  exact (h.fold.off_eq hn₂ hd).symm

theorem Plane.opposite (h : Plane s c) (hn : OnX s j n) (hm : OnY s j m) :
    master path n ≠ master path m := by
  intro he
  obtain ⟨hn₁,hn₂⟩ := h.on_axis (.inl hn)
  obtain ⟨hm₁,hm₂⟩ := h.on_axis (.inr hm)
  have hd := h.fold.sign_congr hn₁ hm₁ hn₂ hm₂ he
  have ht : (2:ℤ)^(j+1) ∣ s.X m-s.X n := by
    have hu : (2:ℤ)^(j+1) ∣ residual s.X m - residual s.X n := by
      by_cases hl : Aligned c (2*j+1) n
      · contradiction
      have hp := prev_grid h.fold hn₁ hl
      have hq := prev_grid h.fold hm₁ hm₂
      have hv := equal_jump h.cumulative h.fold h.ax (first_even h.cumulative h.fold h.ax j)
        (m := m-2^(2*j)) (hp.lower h.fold (Nat.le_succ _))
        (by simpa using (pow_dvd_pow (2:ℤ) (Nat.le_succ _)).trans hd)
      rw [sub_add_cancel,sub_add_cancel] at hv
      have hh : (2:ℤ)^(j+1) ∣ residual s.X (m-2^(2*j)) - residual s.X (n-2^(2*j)) := by
        obtain ⟨r,hr,her⟩ := centered_aligned h.fold hp
        have aux (a b : ℤ) (ha : Aligned c (2*j+2) a) (hb : Aligned c (2*j+2) b) :
            (2:ℤ)^(j+1) ∣ residual s.X a-residual s.X b := by
          apply blocks_congr _ ha hb
          intro u hu
          rw [show 2*j+2 = 2*(j+1) by omega,pow_mul,show (2:ℤ)^2 = 4 by decide]
          exact h.cumulative.divisible h.fold h.ax hu
        rcases her with hr' | hr'
        · rw [hr']
          exact aux _ _ (Near.move hr (by rw [← hr']; simpa using hd)) hr
        · let t := m-2^(2*j)-2^(2*j+1)
          have hd' : (2:ℤ)^(2*j+2) ∣ t-r := by rw [show t-r = m-n by unfold t; omega]; exact hd
          have hs : Aligned c (2*j+2) t := Near.move hr hd'
          have hj (u : ℤ) (hu : Aligned c (2*j+2) u) := first_odd h.cumulative h.basis j u
            (hu.lower h.fold (Nat.le_succ _))
          have ht := dvd_add (dvd_sub (hj t hs) (hj r hr)) (aux t r hs hr)
          rw [hr',show m-2^(2*j) = t+2^(2*j+1) by unfold t; omega]
          convert ht using 1; ring
      simpa using dvd_add hv hh
    have he' := dvd_mul_of_dvd_right ((pow_dvd_pow (2:ℤ) (show j+1 ≤ 2*j+2 by omega)).trans hd) 2
    unfold residual at hu
    convert dvd_add hu he' using 1; ring
  exact hn.2.1 (hm.2.2.move (by rw [← neg_sub]; exact dvd_neg.mpr ht))

end StrictStability.Reader
