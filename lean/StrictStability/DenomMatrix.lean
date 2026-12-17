module

public import StrictStability.Denom

@[expose] public section

open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace StrictStability.Fold.Denom

variable {K : Type} [CommRing K] {ι : Type} [Fintype ι] {R : Subring K} {a b : K}

theorem scaled_mul {M N : Matrix ι ι K}
    (hm : ∀ i j, a * M i j ∈ R) (hn : ∀ i j, b * N i j ∈ R) (i j : ι) :
    (a*b) * (M*N) i j ∈ R := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply R.sum_mem
  intro k _
  rw [mul_mul_mul_comm]; exact R.mul_mem (hm _ _) (hn _ _)

theorem left_mul {M N : Matrix ι ι K}
    (hm : ∀ i j, M i j ∈ R) (hn : ∀ i j, b * N i j ∈ R) (i j : ι) :
    b * (M*N) i j ∈ R := by
  simpa using scaled_mul (M := M) (N := N) (a := 1) (by simpa) hn i j

theorem right_mul {M N : Matrix ι ι K}
    (hm : ∀ i j, a * M i j ∈ R) (hn : ∀ i j, N i j ∈ R) (i j : ι) :
    a * (M*N) i j ∈ R := by
  simpa using scaled_mul (M := M) (N := N) (b := 1) hm (by simpa) i j

theorem scaled_T {f : Form ℂ} {d r : ℂ} {n : ℕ} {S : Subring ℂ}
    (hd : d ∈ S) (hr : d*r = 1) (ha : ∀ i, d^n * f.a (r^2) i ∈ S) (hb : ∀ i, f.b i ∈ S)
    (x : Bool) (i j : Fin f.dim) : d^(n+1) * f.T r (sign x) i j ∈ S := by
  have he (k : Fin f.dim) : f.e k ∈ S := by
    simp only [Form.e, Pi.single_apply]; split; exact S.one_mem; exact S.zero_mem
  have hs (k l : Fin f.dim) : f.shear k l ∈ S :=
    S.mul_mem (S.sub_mem (hb k) (he k)) (he l)
  have hid (k l : Fin f.dim) : (1 : Square f.dim ℂ) k l ∈ S := by
    rw [Matrix.one_apply]; split; exact S.one_mem; exact S.zero_mem
  have ht : sign x ∈ S := by
    unfold sign; split; exact S.one_mem; exact S.neg_mem S.one_mem
  refine right_mul (left_mul (fun k l => S.sub_mem (hid k l) (hs k l)) ?_)
    (fun k l => S.add_mem (hid k l) (hs k l)) i j
  intro k l
  simp only [Companion.step, of_apply,mul_add]
  have h₁ : d^(n+1) * (sign x*r) = sign x*d^n := by rw [pow_succ]; linear_combination sign x*d^n*hr
  apply S.add_mem
  · split
    · rw [mul_sub,← mul_assoc (d^(n+1)) _ (f.a _ k),h₁,mul_assoc]
      exact S.sub_mem (S.mul_mem (S.pow_mem hd _) (hb k)) (S.mul_mem ht (ha k))
    · rw [mul_zero]; exact S.zero_mem
  · split_ifs <;> first | rw [mul_zero]; exact S.zero_mem | rw [h₁]; exact S.mul_mem ht (S.pow_mem hd _)

theorem pos_T {d r : ℂ} (hd : d ∈ pos) (hr : d*r = 1) (x : Bool) (i j : Fin Herm.plus.dim) :
    d^21 * Herm.plus.T r (sign x) i j ∈ pos := scaled_T hd hr (pos_a hd hr) pos_b x i j

theorem neg_T {d r : ℂ} (hd : d ∈ neg) (hr : d*r = 1) (x : Bool) (i j : Fin Signed.minus.dim) :
    d^33 * Signed.minus.T r (sign x) i j ∈ neg := scaled_T hd hr (neg_a hd hr) neg_b x i j

end StrictStability.Fold.Denom
