module

public import StrictStability.SchurPaths
public import StrictStability.MarkedBounds

@[expose] public section

/-! Closed binary paths rotate to a concatenation of complete returns. -/

open Matrix StrictStability.Weighted
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
namespace PairCode
variable (G : M ι) (H : Fin k → M ι)

private def FromHub (n : ℕ) (q : State k) (W : M ι) : Prop :=
  W = 0 ∨ ∃ v : List (Fin k), match q with
    | .inr true => W = wordProd (family G H) v ∧ (n = 0 ∨ v ≠ [])
    | .inr false => W = wordProd (family G H) v ∧ v ≠ []
    | .inl _ => W = G * wordProd (family G H) v

private theorem fromHub_step {q : State k} {W : M ι} {n : ℕ} (h : FromHub G H n q W) (b : Bool) :
    FromHub G H (n+1) (step G H b q).1 ((step G H b q).2 * W) := by
  rcases h with rfl | ⟨v, hv⟩
  · exact .inl (mul_zero _)
  rcases q with i | (_ | _)
  · cases b with
    | false =>
      by_cases hi : i.val < k
      · simp only [step, dite_eq_left hi, one_mul]
        exact .inr ⟨v, hv⟩
      · simp only [step, hi, ↓reduceDIte, zero_mul]
        exact .inl rfl
    | true =>
      by_cases hi : 0 < i.val
      · let e : Fin k := ⟨i.val-1, by omega⟩
        simp only [step, dite_eq_left hi]
        right
        refine ⟨v ++ [e], ?_, by simp⟩
        change W = G * wordProd (family G H) v at hv
        rw [hv, wordProd_append, show wordProd (family G H) [e] = H e * G by simp [wordProd, family]]
        exact (Matrix.mul_assoc _ _ _).symm
      · simp only [step, hi, ↓reduceDIte, zero_mul]
        exact .inl rfl
  · cases b with
    | false =>
      simp only [step, one_mul]
      exact .inr ⟨v, hv.1, .inr hv.2⟩
    | true => exact .inl (zero_mul _)
  · cases b with
    | false => exact .inl (zero_mul _)
    | true => exact .inr ⟨v, congrArg (G * ·) hv.1⟩

private theorem fromHub_run (w : List Bool) :
    FromHub G H w.length (run (step G H) w hub).1 (run (step G H) w hub).2 := by
  induction w using List.reverseRecOn with
  | nil => exact .inr ⟨[], rfl, .inl rfl⟩
  | append_singleton w b ih =>
    rw [run_append, run_singleton, List.length_append, List.length_singleton]
    exact fromHub_step G H ih b

private def distance : State k → ℕ
  | .inr true => 0
  | .inr false => 1
  | .inl i => k+2-i.val

omit [Fintype ι] in
private theorem distance_step (p : State k) (hp : p ≠ hub) (b : Bool) :
    distance (step G H b p).1 < distance p := by
  rcases p with i | (_ | _)
  · cases b <;> simp only [step] <;> split_ifs <;> simp [distance] <;> omega
  · cases b <;> simp [step, distance, hub]
  · exact False.elim (hp rfl)

private theorem closed_decay (ha : AllDecay (family G H)) (w : List Bool) (hw : w ≠ [])
    (p : State k) (hp : (run (step G H) w p).1 = p) : PowerDecay (run (step G H) w p).2 := by
  induction p using WellFounded.induction (measure (distance (k := k))).wf generalizing w with
  | h p ih =>
    by_cases h : p = hub
    · subst p
      have hr := fromHub_run G H w
      rw [hp] at hr
      rcases hr with hz | ⟨v, he, hv⟩
      · rw [hz]; exact PowerDecay.zero
      · rw [he]
        exact ha v (hv.resolve_left (by simpa using hw))
    · cases w with
      | nil => contradiction
      | cons b w =>
        simp only [run, Weighted.comp] at hp ⊢
        have ht := ih (step G H b p).1 (distance_step G H p h b) (w ++ [b]) (by simp)
        simp only [run_append, run_singleton, hp] at ht
        exact (ht trivial).cyclic

theorem pair_decay {C : ℝ} (hb : ProductBound (pair G H) C) (ha : AllDecay (family G H)) :
    AllDecay (pair G H) := decay_of_closed _ hb (closed_decay G H ha)

end PairCode

namespace Marked
variable [Nonempty ι] [NeZero k] (D : Fin k → Matrix ι ι ℝ) (mark : Fin k → Bool)

theorem binary_decay {C : ℝ} (hc : 0 < C) (hd : ProductBound D C) (ha : AllDecay D)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) : AllDecay (binary D mark t) := by
  obtain ⟨_, _, hb⟩ := binary_bounded D mark hc hd
  obtain ⟨_, _, hk⟩ := clocks_bounded mark
  have he : AllDecay (edges D mark t) := parallel_decay _ _ ha (hk t ht hu)
  apply PairCode.pair_decay _ _ (hb t ht hu)
  intro w hw
  have hs := cancel_basis (ι := ι) _ _ Clock.change_basis.2
  have ht' := cancel_basis (ι := ι) _ _ Clock.change_basis.1
  change PowerDecay (wordProd (returns D mark t) w)
  rw [change_word _ _ _ _ hs ht' (returns_eq D mark t)]
  exact (he w hw).change hs ht'

theorem binary_schur {C : ℝ} (hc : 0 < C) (hd : ProductBound D C) (ha : AllDecay D)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (w : List Bool) (hw : w ≠ []) :
    StrictlySchur (wordProd (binary D mark t) w) :=
  (binary_decay D mark hc hd ha ht hu w hw).strictlySchur

end Marked
end StrictStability


