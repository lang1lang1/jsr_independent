module

public import StrictStability.DenomHerm

@[expose] public section

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Denom
open Herm

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem action_int {M : Matrix ι ι ℂ} {d : ℤ} (hm : ∀ i j, (d:ℂ)^21 * M i j ∈ pos) (p q : ι × ι) :
    ∃ z : ℤ, 2*((d:ℝ)^42 * action M p q) = z := by
  have he := pos_act hm p q
  rw [basis_output] at he
  split at he
  · apply (coordinates (y := 0) _).1
    simpa using he
  · split at he
    · apply (coordinates (y := (d:ℝ)^42 * action M p.swap q) _).1
      push_cast; convert he using 1; ring
    · have h : ((↑((d:ℝ)^42 * action M p.swap q) : ℂ) + u* ↑(-((d:ℝ)^42 * action M p q))) ∈ pos := by
        push_cast; convert he using 1; ring
      obtain ⟨z,hz⟩ := (coordinates h).2
      exact ⟨-z,by push_cast; linarith⟩

theorem pos_raw {d : ℤ} {r : ℝ} (hr : (d:ℝ)*r = 1) (x : Bool) (i j : Positive.Space) :
    ∃ z : ℤ, (2*(d:ℝ)^45)*Positive.raw r x i j = z := by
  have hd : (d:ℂ) ∈ pos := ⟨d,0,by simp⟩
  have hc : (d:ℂ)*(r:ℂ) = 1 := by exact_mod_cast hr
  obtain ⟨z,hz⟩ := action_int (pos_T hd hc x) i.2 j.2
  refine ⟨Sym.cube (linear d x) i.1 j.1*z,?_⟩
  rw [Positive.raw,kroneckerMap_apply,Int.cast_mul,cube hr,← hz]
  ring

def integers : Subring ℝ := (Int.castRingHom ℝ).range

theorem centered {κ : Type} [Fintype κ] [DecidableEq κ] (o : κ) {M : Matrix κ κ ℝ} {t : ℝ}
    (hm : ∀ i j, ∃ z : ℤ, t*M i j = z) (i j : κ) :
    ∃ z : ℤ, (t * Fintype.card κ)*Centering.change o M i j = z := by
  have hi {x : ℝ} (h : ∃ z : ℤ, x = z) : x ∈ integers := by obtain ⟨z,rfl⟩ := h; exact ⟨z,rfl⟩
  have ho : (1:ℝ) ∈ integers := integers.one_mem
  have hz : (0:ℝ) ∈ integers := integers.zero_mem
  have h₁ (i j : κ) : Centering.basis o i j ∈ integers := by
    simp only [Centering.basis,of_apply]; split_ifs <;> first | assumption | apply integers.sub_mem <;> assumption
  have h₂ (i j : κ) : (Fintype.card κ : ℝ)*Centering.dual o i j ∈ integers := by
    have : Nonempty κ := ⟨o⟩
    have hn : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have hk : (Fintype.card κ : ℝ) ∈ integers := hi ⟨Fintype.card κ,by simp⟩
    simp only [Centering.dual,of_apply]; split_ifs <;> simp only [mul_sub,mul_zero,mul_one,mul_inv_cancel₀ hn]
    all_goals first | assumption | apply integers.sub_mem <;> assumption
  obtain ⟨z,hz'⟩ := scaled_mul (left_mul h₁ (fun i j => hi (hm i j))) h₂ i j
  exact ⟨z,hz'.symm⟩

end StrictStability.Fold.Denom

namespace StrictStability.Fold.Positive

theorem denominator (k : ℕ) (x : Bool) (i j : Space) :
    ∃ z : ℤ, (1764*2^(45*k+1):ℝ) * pair (1/2^k) x i j = z := by
  have hd : ((2^k:ℤ) : ℝ)*(1/2^k) = 1 := by push_cast; field_simp
  obtain ⟨z,hz⟩ := Denom.centered (0 : Space) (Denom.pos_raw hd x) i j
  refine ⟨z,?_⟩
  rw [← hz,pair,Function.comp_apply]
  simp only [Space,Fintype.card_prod,Fintype.card_fin,Int.cast_pow,Int.cast_ofNat,← pow_mul,
    pow_succ]
  push_cast; ring

end StrictStability.Fold.Positive

