module

public import StrictStability.Structural

@[expose] public section

open Matrix StrictStability.Marked
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace StrictStability.Universal

private theorem extremal_change {ι α : Type} [Fintype ι] [DecidableEq ι]
    {A B : α → Matrix ι ι ℝ} {U V : Matrix ι ι ℝ}
    (hu : U * V = 1) (hv : V * U = 1) (h : ∀ i, B i = U * A i * V)
    {x : ℤ → α} (he : Extremal B x) : Extremal A x := by
  obtain ⟨c,hc,he⟩ := he
  refine ⟨c/(‖U‖*‖V‖+1),by positivity,fun i n => (div_le_iff₀' (by positivity)).mpr ?_⟩
  exact (he i n).trans ((change_norm _ _ _ _ hu hv h _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))

/-- A return is nonnegative and selects precisely the extremal paths whose
marks are extremal for the clock at the specified parameter. -/
theorem selector {k d : ℕ} [NeZero k] [NeZero d] (D : Fin k → Square d ℝ) (m : Fin k → Bool)
    (hn : ∀ i j l, 0 ≤ D i j l) {C : ℝ} (hc : 0 < C) (hb : ProductBound D C)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    (∀ i j l, 0 ≤ Marked.returns D m t i j l) ∧
    (∃ K, 0 < K ∧ ProductBound (Marked.returns D m t) K) ∧
    (∀ x, Extremal (Marked.returns D m t) x ↔
      Extremal D x ∧ Extremal (fun bit => Clock.edge bit t) (m ∘ x)) := by
  obtain ⟨K,hK,hk⟩ := returns_bound D m hc hb
  refine ⟨?_,⟨K,zero_lt_one.trans_le hK,hk t ht hu⟩,fun x => ?_⟩
  · rintro i ⟨j,a⟩ ⟨l,b⟩
    rw [returns,PairCode.family,H,G,← mul_kronecker_mul,mul_one,kroneckerMap_apply,Matrix.mul_apply]
    exact mul_nonneg (hn i j l) (Finset.sum_nonneg fun u _ =>
      mul_nonneg ((Clock.nonnegative ht hu (m i)).2 a u) ((Clock.nonnegative ht hu (m i)).1 u b))
  · obtain ⟨B,hB,hb'⟩ := clocks_bounded m
    have hs := cancel_basis (ι := Fin d) _ _ Clock.change_basis.2
    have hv := cancel_basis (ι := Fin d) _ _ Clock.change_basis.1
    have he (i : Fin k) : edges D m t i = basis (Fin d) Clock.T * returns D m t i * basis (Fin d) Clock.S := by
      rw [returns_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,one_mul,Matrix.mul_assoc,hv,mul_one]
    refine Iff.trans (b := Extremal (edges D m t) x)
      ⟨extremal_change hs hv (returns_eq D m t),extremal_change hv hs he⟩ ?_
    rw [edges,parallel_extremal D _ hc (zero_lt_one.trans_le hB) hb (hb' t ht hu),clock,extremal_map]

end StrictStability.Universal
