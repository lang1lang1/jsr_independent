module

public import StrictStability.DenomSym

@[expose] public section

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Denom
open Herm

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem pos_conj {z : ℂ} (h : z ∈ pos) : conj z ∈ pos := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a-b,-b,?_⟩
  simp [Herm.alpha,map_ofNat]; ring

theorem pos_u : u ∈ pos := ⟨1,2,by simp [Herm.alpha]; ring⟩

omit [Fintype ι] in
theorem pos_basis (p q : ι × ι) : basis p q ∈ pos := by
  have he (p q : ι × ι) : unit p q ∈ pos := by unfold unit; split; exact pos.one_mem; exact pos.zero_mem
  simp only [basis,of_apply]; split_ifs
  · exact he _ _
  · exact pos.add_mem (he _ _) (pos.mul_mem pos_u (he _ _))
  · exact pos.sub_mem (he _ _) (pos.mul_mem pos_u (he _ _))

theorem pos_act {M : Matrix ι ι ℂ} {d : ℤ} (hm : ∀ i j, (d:ℂ)^21 * M i j ∈ pos) (p q : ι × ι) :
    (d:ℂ)^42 * (act M * basis : Matrix (ι × ι) (ι × ι) ℂ) p q ∈ pos := by
  apply right_mul _ pos_basis
  rintro ⟨a,b⟩ ⟨i,j⟩
  rw [act,kroneckerMap_apply,map_apply,show (42:ℕ)=21+21 by decide,pow_add,mul_mul_mul_comm]
  exact pos.mul_mem (hm a i) (by simpa using pos_conj (hm b j))

theorem coordinates {x y : ℝ} (h : (x:ℂ) + u*y ∈ pos) :
    (∃ a : ℤ, 2*x = a) ∧ (∃ b : ℤ, 2*y = b) := by
  obtain ⟨a,b,he⟩ := h
  have he' := congrArg (conj : ℂ → ℂ) he
  simp [Herm.alpha,map_ofNat] at he he'
  refine ⟨⟨2*a-b,?_⟩,⟨b,?_⟩⟩
  · apply Complex.ofReal_injective
    push_cast
    linear_combination he + he'
  · apply Complex.ofReal_injective
    push_cast
    apply mul_left_cancel₀ u_ne
    linear_combination he - he'

theorem basis_output (M : Matrix ι ι ℂ) (p q : ι × ι) :
    (act M * basis : Matrix (ι × ι) (ι × ι) ℂ) p q =
    if p.1 = p.2 then (action M p q : ℂ) else if p.1 < p.2 then
       (action M p q : ℂ) + u*action M p.swap q else (action M p.swap q : ℂ) - u*action M p q := by
  have he : basis * complexAction M = act M * basis := by rw [complexAction,← mul_assoc,basis_dual,one_mul]
  rw [← he, Matrix.mul_apply]
  simp only [basis,of_apply,real_action]
  split_ifs <;> simp [unit,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ite_mul]

end StrictStability.Fold.Denom

