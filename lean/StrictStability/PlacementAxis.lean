module

public import StrictStability.PlacementPath

@[expose] public section

namespace StrictStability.Reader.Placement
noncomputable section
variable {j k : ℕ} {n t u : ℤ}

theorem witness (j : ℕ) : ∃ n, OnX samples j n ∧ master path n = true := by
  let r := c (2*j+2)
  have hr : Aligned c (2*j+2) r := by simp [r,Aligned]
  have hl := hr.lower hc (Nat.le_succ _)
  let n := r+2^(2*j)
  have hn := (hl.lower hc (Nat.le_succ _)).shift
  have he : ¬ Aligned c (2*j+1) n := by
    intro h
    obtain ⟨z,hz⟩ := Near.sub (a := c) (u := n) (v := r) h hl
    rw [pow_succ,show n-r = 2^(2*j) by unfold n; omega] at hz
    have hh : (2:ℤ)^(2*j) * 1 = 2^(2*j)*(2*z) := by linear_combination hz
    have := mul_left_cancel₀ (by positivity : (2:ℤ)^(2*j) ≠ 0) hh
    omega
  have hy : Near B (Y n) (j+1) := by
    have h0 := (rows hl).2.1
    rw [jump,mul_eq_zero] at h0
    have hh := h0.resolve_right (fun h => by have := ha.sq r; simp [h] at this)
    have hv : Y n - Y r = 2 * 2^(2*j) := by unfold n; unfold residual at hh; linear_combination hh
    apply (alignedY (j := j+1) hr).move
    rw [hv,pow_succ']; exact mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  have hx : ¬ Near A (X n) (j+1) := by
    intro h
    have hm := (align_iff (j+1) n).mpr ⟨h,hy⟩
    exact he (hm.lower hc (by omega))
  refine ⟨n,⟨(alignedX hn).change (canon_same A).symm,fun h => hx (h.change (canon_same A)),
    hy.change (canon_same B).symm⟩,?_⟩
  have hz := at_mid hr
  rw [sig_even] at hz
  change x n = true
  exact (by decide : ∀ b, signZ b = 1 → b = true) _ hz

theorem onX (hx : Spot A j t (X n)) (hy : Near B (Y n) (j+1)) : OnX samples j n :=
  ⟨(hx.near ca).change (canon_same A).symm,fun h => hx.away ca (h.change (canon_same A)),
    hy.change (canon_same B).symm⟩

theorem onY (hy : Spot B j u (Y n)) (hx : Near A (X n) (j+1)) : OnY samples j n :=
  ⟨(hy.near cb).change (canon_same B).symm,fun h => hy.away cb (h.change (canon_same B)),
    hx.change (canon_same A).symm⟩

theorem horizontal (hx : Spot A j t (X n)) (hy : Near B (Y n) (j+1)) : typeA (path n) := by
  obtain ⟨m,hm,he⟩ := witness j
  refine ⟨(plane_ok.sameX (onX hx hy) hm).trans he,?_⟩
  rw [p,Reader.hx,sign_at (i := 0) (n := n) hx,sign_at (i := 1) (n := n) (hx.along hy cb)]
  simp [mulSign]

theorem vertical (hy : Spot B j u (Y n)) (hx : Near A (X n) (j+1)) : typeB (path n) := by
  obtain ⟨m,hm,he⟩ := witness j
  have hn := plane_ok.opposite hm (onY hy hx)
  rw [he] at hn
  refine ⟨(by decide : ∀ a : Bool, true ≠ a → a = false) _ hn,?_⟩
  rw [q,Reader.hy,sign_at (i := 2) (n := n) hy,sign_at (i := 3) (n := n) (hy.along hx ca)]
  simp [mulSign]

end
end StrictStability.Reader.Placement
