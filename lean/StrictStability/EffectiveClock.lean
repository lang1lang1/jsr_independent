module

public import StrictStability.EffectiveEntries

@[expose] public section

open Matrix StrictStability.Marked
open scoped Kronecker
noncomputable section
namespace StrictStability.Universal

private theorem effective_affine (W : ℝ → Clock.Mat) (ha : Clock.Affine W)
    (hq : ∀ t : ℚ, RationalEntries (W t)) (a b : Fin 5) :
    Effective fun e => W (select e) a b := by
  have h₀ : RationalEntries (W 0) := by simpa using hq 0
  have h₁ : RationalEntries (W 1) := by simpa using hq 1
  simp only [ha (select _),Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact (Effective.of_rational (h₀ a b)).add (effective_select.mul (Effective.of_rational ((h₁.sub h₀) a b)))

theorem effective_returns {k d : ℕ} (D : Fin k → Square d ℝ) (m : Fin k → Bool)
    (hq : ∀ i, RationalEntries (D i)) (i : Fin k) (a b : Fin d × Fin 5) :
    Effective fun e => Marked.returns D m (select e) i a b := by
  have hK := effective_affine Clock.K (Clock.affine false).1 (fun q => (Clock.rational q false).1)
  have hH := effective_affine (Clock.H (m i)) (Clock.affine (m i)).2 (fun q => (Clock.rational q (m i)).2)
  simp only [returns,PairCode.family,H,G,← mul_kronecker_mul,mul_one]
  simp only [kroneckerMap_apply,Matrix.mul_apply]
  exact (Effective.of_rational (hq i a.1 b.1)).mul
    (Effective.sum Finset.univ (fun j => (hH a.2 j).mul (hK j b.2)))

theorem effective_binary {k : ℕ} {ι : Type} [DecidableEq ι]
    (D : ℕ → Fin k → Matrix ι ι ℝ) (m : Fin k → Bool)
    (hq : ∀ i a b, Effective fun e => D e i a b) (t : ℚ) (bit : Bool) (a b : Marked.Space k ι) :
    Effective fun e => Marked.binary (D e) m t bit a b := by
  have hg : RationalEntries (G ι t) := RationalEntries.one.tensor (Clock.rational t false).1
  have hh (i : Fin k) (u v : ι × Fin 5) : Effective fun e => H (D e) m t i u v :=
    (hq i u.1 v.1).mul (Effective.of_rational ((Clock.rational t (m i)).2 u.2 v.2))
  have hz : Effective fun _ => (0 : ℝ) := by simpa using Effective.const 0
  have gate (p : Prop) [Decidable p] {f : ℕ → ℝ} (hf : Effective f) :
      Effective fun e => if p then f e else 0 := by
    by_cases h : p
    · simpa only [ite_eq_left h] using hf
    · simpa only [ite_eq_right h] using hz
  unfold Marked.binary PairCode.pair Weighted.matrix
  rcases a with ⟨p,u⟩
  rcases b with ⟨q,v⟩
  have ho := Effective.of_rational (RationalEntries.one u v)
  rcases q with q | (_ | _)
  · cases bit
    · by_cases h : q.val < k <;> simp only [Matrix.of_apply,PairCode.step,h,↓reduceDIte]
      · exact gate _ ho
      · exact gate _ hz
    · by_cases h : 0 < q.val <;> simp only [Matrix.of_apply,PairCode.step,h,↓reduceDIte]
      · exact gate _ (hh ⟨q.val-1,by omega⟩ u v)
      · exact gate _ hz
  · cases bit <;> simp only [Matrix.of_apply,PairCode.step]
    · exact gate _ ho
    · exact gate _ hz
  · cases bit <;> simp only [Matrix.of_apply,PairCode.step]
    · exact gate _ hz
    · exact gate _ (Effective.of_rational (hg u v))

end StrictStability.Universal

