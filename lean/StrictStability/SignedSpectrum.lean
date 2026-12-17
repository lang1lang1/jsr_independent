module

public import StrictStability.Signed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Normed.Algebra.Spectrum

@[expose] public section

/-! The two complex summands give the same spectral radius for every word. -/

open Matrix
open scoped ComplexConjugate ENNReal
noncomputable section
namespace StrictStability.Fold.Signed

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem charpoly_of_intertwine {M : Matrix ι ι ℂ} {R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ}
    (h : transform * (Rat.castHom ℂ).mapMatrix R = splitRep M * transform) :
    ((Rat.castHom ℂ).mapMatrix R).charpoly = M.charpoly * M.charpoly.map (starRingEnd ℂ) := by
  have hu : IsUnit (transform (ι := ι)).det := isUnit_iff_ne_zero.mpr det_transform
  rw [← Matrix.nonsing_inv_mul_cancel_left transform ((Rat.castHom ℂ).mapMatrix R) hu, h,
    charpoly_mul_comm, Matrix.mul_nonsing_inv_cancel_right _ _ hu, splitRep,
    charpoly_fromBlocks_zero₂₁, charpoly_map]

theorem word_charpoly (r : ℚ) (w : List Bool) :
    ((Rat.castHom ℂ).mapMatrix (w.map (rational r)).reverse.prod).charpoly =
      (w.map (raw r)).reverse.prod.charpoly * (w.map (raw r)).reverse.prod.charpoly.map (starRingEnd ℂ) := by
  rw [rational_word, RingHom.mapMatrix_apply, charpoly_map, charpoly_reindex, ← charpoly_map]
  exact charpoly_of_intertwine (word_spec r w)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem spectrum_of_factor {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : A.charpoly = B.charpoly * B.charpoly.map (starRingEnd ℂ)) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ z ∈ spectrum ℂ B ∨ conj z ∈ spectrum ℂ B := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, h, Polynomial.IsRoot,
    Polynomial.eval_mul, mul_eq_zero]
  apply or_congr Iff.rfl
  have he := Polynomial.eval_map_apply (p := B.charpoly) (starRingEnd ℂ) (conj z)
  simp only [starRingEnd_self_apply] at he
  rw [he, map_eq_zero_iff _ (starRingEnd ℂ).injective]

private theorem radius_of_spectrum {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : ∀ z : ℂ, z ∈ spectrum ℂ A ↔ z ∈ spectrum ℂ B ∨ conj z ∈ spectrum ℂ B) :
    spectralRadius ℂ A = spectralRadius ℂ B := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rcases (h z).mp hz with h|h
    · exact le_iSup₂_of_le z h le_rfl
    · exact le_iSup₂_of_le (conj z) h (by simp)
  · exact iSup₂_le fun z hz => le_iSup₂_of_le z ((h z).mpr (.inl hz)) le_rfl

theorem word_spectrum (r : ℚ) (w : List Bool) (z : ℂ) :
    z ∈ spectrum ℂ ((Rat.castHom ℂ).mapMatrix (w.map (rational r)).reverse.prod) ↔
      z ∈ spectrum ℂ (w.map (raw r)).reverse.prod ∨ conj z ∈ spectrum ℂ (w.map (raw r)).reverse.prod :=
  spectrum_of_factor (word_charpoly r w) z

theorem word_radius (r : ℚ) (w : List Bool) :
    spectralRadius ℂ ((Rat.castHom ℂ).mapMatrix (w.map (rational r)).reverse.prod) =
      spectralRadius ℂ (w.map (raw r)).reverse.prod :=
  radius_of_spectrum (word_spectrum r w)

end StrictStability.Fold.Signed

