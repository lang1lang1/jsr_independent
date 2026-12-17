module

public import StrictStability.PlacementDiagonal

@[expose] public section

namespace StrictStability.Reader.Placement
noncomputable section
variable {j k : ℕ} {n t u : ℤ}

theorem atX (hx : Spot A j t (X n)) : samples.AtX n j :=
  point_of_spot samples.ax (canon_same A) hx

theorem atY (hy : Spot B j u (Y n)) : samples.AtY n j :=
  point_of_spot samples.ay (canon_same B) hy

theorem neighbor (hx : Spot A j t (X n)) (hy : Near B (Y n) (j+1))
    (h : neighborTest (path n)) : ∃ k, samples.AtY n k ∧ (k = j+1 ∨ k = j+2) := by
  by_cases hy' : Near B (Y n) (j+2)
  · have hn : ¬ Near B (Y n) (j+3) := by
      intro he
      apply h
      exact (sign_at (i := 3) (n := n) (hx.transverse he ca)).trans (sign_at (i := 0) (n := n) hx).symm
    obtain ⟨_,hs⟩ := get_spot cb hy' hn
    exact ⟨_,atY hs,.inr rfl⟩
  · obtain ⟨_,hs⟩ := get_spot cb hy hy'
    exact ⟨_,atY hs,.inl rfl⟩

theorem along_time (h : childTest (path n)) (hn : Aligned c k n) : Near B (Y n) k := by
  induction k with
  | zero => simp [Near]
  | succ k ih =>
    by_contra hbad
    obtain ⟨u,hu⟩ := get_spot cb (ih (hn.lower hc (Nat.le_succ _))) hbad
    have he : firstSign (path n) (.inl 4) = Reader.hy (path n) :=
      (sign_at (i := 4) (n := n) (hu.along (show Near c n (k+1) from hn) cc)).trans
        (sign_at (i := 2) (n := n) hu).symm
    rw [h.1,h.2] at he
    exact (by decide : ∀ a : Bool, (!a) ≠ a) _ he

theorem child (hx : Spot A j t (X n)) (hy : Near B (Y n) (j+1))
    (h : childTest (path n)) : ∃ k, samples.AtY n k ∧ (k = 2*j ∨ k = 2*j+1 ∨ k = 2*j+2) := by
  obtain ⟨hn,hn'⟩ := plane_ok.on_axis (.inl (onX hx hy))
  have hl := along_time h hn
  have hh : ¬ Near B (Y n) (2*j+3) := by
    intro he
    obtain ⟨s,hs⟩ := get_spot cc hn hn'
    have eq : firstSign (path n) (.inl 4) = x n := by
      rw [sign_at (i := 4) (n := n) (hs.transverse he cc),x,read cc σ hs]
      simp [σ,mulSign]
    have ho : firstSign (path n) (.inl 4) = !(x n) := h.2
    rw [eq] at ho
    exact (by decide : ∀ a : Bool, a ≠ (!a)) _ ho
  by_cases h₁ : Near B (Y n) (2*j+1)
  · by_cases h₂ : Near B (Y n) (2*j+2)
    · obtain ⟨_,hs⟩ := get_spot cb h₂ hh
      exact ⟨_,atY hs,.inr (.inr rfl)⟩
    · obtain ⟨_,hs⟩ := get_spot cb h₁ h₂
      exact ⟨_,atY hs,.inr (.inl rfl)⟩
  · obtain ⟨_,hs⟩ := get_spot cb hl h₁
    exact ⟨_,atY hs,.inl rfl⟩

theorem diag_time (hx : Spot A j t (X n)) (hy : Spot B j u (Y n)) :
    Aligned c (2*j+1) n ∧ ¬ Aligned c (2*j+2) n := by
  have hl := (align_iff j n).mpr ⟨hx.near ca,hy.near cb⟩
  refine ⟨(sum_iff hl).mp ?_,fun h => hx.away ca (alignedX (j := j+1) h)⟩
  have hd {a : Center} {v r : ℤ} (ha : Coherent a) (hs : Spot a j r v) :
      (2:ℤ)^(j+1) ∣ v-a (j+1)-2^j := by
    have hr : (2:ℤ)^(j+1) ∣ 2^j*(2*r) := by rw [pow_succ]; exact ⟨r,by ring⟩
    convert dvd_add (dvd_add ((pow_dvd_pow _ (Nat.le_succ (j+1))).trans hs) (ha (Nat.le_succ (j+1)))) hr using 1
    ring
  have hi : (2:ℤ)^(j+1) ∣ 2^j+2^j := by rw [← mul_two,pow_succ]
  convert dvd_add (dvd_add (hd ca hx) (hd cb hy)) hi using 1; ring

theorem diagonal (hx : Spot A j t (X n)) (hy : Spot B j u (Y n)) :
    typeC (path n) ∧ firstSign (path n) (.inl 4) = Reader.hy (path n) := by
  obtain ⟨hn,hne⟩ := diag_time hx hy
  have hs : x n = mulSign (χ t) (χ u) := by
    have hh := prev_grid hc hn hne
    have he := diagonal_sign hh (t := t) (u := u) (by simpa using hx) (by simpa using hy)
    rwa [sub_add_cancel] at he
  have hu := sign_at (i := 0) (n := n) hx
  have hv := sign_at (i := 2) (n := n) hy
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [p,Reader.hx,hu,sign_at (i := 1) (n := n) (hx.diagonal hy),flipχ]; cases χ t <;> rfl
  · rw [q,Reader.hy,hv,sign_at (i := 3) (n := n) (hy.diagonal hx),flipχ]; cases χ u <;> rfl
  · rw [Reader.hx,Reader.hy,hu,hv]; exact hs
  · exact (sign_at (i := 4) (n := n) (hy.along (hn.lower hc (show j+1 ≤ 2*j+1 by omega)) cc)).trans hv.symm

end
end StrictStability.Reader.Placement

