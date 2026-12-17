module

public import StrictStability.Schur
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-! Decay on closed paths implies decay on all repeated input words. -/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.Weighted

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]
variable (f : α → Arrow Q ι)

omit [Fintype Q] [DecidableEq Q] in
theorem run_repeat (w : List α) (q : Q) (hq : (run f w q).1 = q) (n : ℕ) :
    run f (repeatWord w n) q = (q, (run f w q).2 ^ n) := by
  induction n with
  | zero => simp [repeatWord, run]
  | succ n ih =>
    rw [repeatWord_add, run_append, ih]
    simp [repeatWord, hq, pow_succ']

private theorem repeat_mul (w : List α) (b n : ℕ) : repeatWord w (b * n) = repeatWord (repeatWord w b) n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => rw [Nat.mul_succ, repeatWord_add, ih, repeatWord_add]; simp [repeatWord]

omit [DecidableEq Q] in
private theorem repetition (s : ℕ → Q) : ∃ a b : ℕ, 0 < b ∧ s (a+b) = s a := by
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite s
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨m, n-m, by omega, by rwa [Nat.add_sub_of_le h.le, eq_comm]⟩
  · exact ⟨n, m-n, by omega, by rwa [Nat.add_sub_of_le h.le]⟩

theorem decay_of_closed {C : ℝ} (hb : ProductBound (fun a => matrix (f a)) C)
    (hc : ∀ (w : List α), w ≠ [] → ∀ p : Q, (run f w p).1 = p → PowerDecay (run f w p).2) :
    AllDecay (fun a => matrix (f a)) := by
  intro w hw
  let R := fun n => run f (repeatWord w n)
  have hR (a b : ℕ) (p : Q) : R (a+b) p = ((R b (R a p).1).1, (R b (R a p).1).2 * (R a p).2) := by
    simp only [R, repeatWord_add, run_append]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb [])
  let B : ℝ := Fintype.card ι * C + 1
  have hB : 0 < B := by unfold B; positivity
  have hb' (n : ℕ) (p : Q) : ‖(R n p).2‖ ≤ B := by
    apply (norm_weight_le _ _).trans
    rw [show R n = run f (repeatWord w n) from rfl, ← word_matrix]
    exact (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  have hlim (p : Q) : Tendsto (fun n => (R n p).2) atTop (𝓝 0) := by
    obtain ⟨a,b,hb0,he⟩ := repetition (fun n => (R n p).1)
    simp only [hR] at he
    have hne : repeatWord w b ≠ [] := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
      simp [repeatWord, List.replicate_succ, hw]
    have ht := hc (repeatWord w b) hne (R a p).1 he
    have hsub : Tendsto (fun n => (R (a+b*n) p).2) atTop (𝓝 0) := by
      have he' (n : ℕ) : (R (a+b*n) p).2 = (R b (R a p).1).2 ^ n * (R a p).2 := by
        rw [hR]
        simp only [R, repeat_mul, run_repeat f _ _ he]
      simp only [he']
      simpa [R] using ht.mul_const (R a p).2
    apply NormedAddGroup.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := (NormedAddGroup.tendsto_nhds_zero.mp hsub (ε/B) (by positivity)).exists
    filter_upwards [eventually_ge_atTop (a+b*n)] with m hm
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hR]
    exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right (hb' _ _) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' hB).mp hn))
  have he (n : ℕ) : wordProd (fun a => matrix (f a)) w ^ n = matrix (R n) := by
    rw [← repeatWord_prod, word_matrix]
  unfold PowerDecay
  simp only [he]
  apply tendsto_pi_nhds.mpr
  rintro ⟨q,i⟩
  apply tendsto_pi_nhds.mpr
  rintro ⟨p,j⟩
  apply NormedAddGroup.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp (hlim p) ε hε] with n hn
  simp only [matrix, Matrix.of_apply]
  split
  · exact (entry_norm_le _ _ _).trans_lt hn
  · simpa using hε

end StrictStability.Weighted

