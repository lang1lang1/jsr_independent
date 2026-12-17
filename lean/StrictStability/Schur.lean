module

public import StrictStability.Parallel
public import Mathlib.Analysis.Normed.Algebra.Spectrum

@[expose] public section

/-! Decay of repeated words and the complex spectral radius. -/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace StrictStability

variable {α ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def PowerDecay (M : Matrix ι ι ℝ) := Tendsto (fun n : ℕ => M ^ n) atTop (𝓝 0)

def AllDecay (A : α → Matrix ι ι ℝ) := ∀ w : List α, w ≠ [] → PowerDecay (wordProd A w)

def StrictlySchur (M : Matrix ι ι ℝ) := spectralRadius ℂ (M.map Complex.ofReal) < 1

theorem PowerDecay.strictlySchur {M : Matrix ι ι ℝ} (h : PowerDecay M) : StrictlySchur M := by
  let A := M.map Complex.ofReal
  have ht : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0) := by
    have he (n : ℕ) : A ^ n = (M ^ n).map Complex.ofReal := (M.map_pow Complex.ofRealHom n).symm
    simp only [he]
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hij : Tendsto (fun n : ℕ => (M ^ n) i j) atTop (𝓝 0) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hij
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and
    ((NormedAddGroup.tendsto_nhds_zero.mp ht) 1 zero_lt_one)).exists
  have hs := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) A n hn.ne').trans
    (spectralRadius_le_nnnorm (𝕜 := ℂ) _)
  exact lt_of_not_ge fun h' => (not_lt_of_ge ((one_le_pow₀ h').trans hs))
    (ENNReal.coe_lt_one_iff.mpr (NNReal.coe_lt_one.mp hn'))

theorem PowerDecay.zero : PowerDecay (0 : Matrix ι ι ℝ) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp

theorem PowerDecay.cyclic {U V : Matrix ι ι ℝ} (h : PowerDecay (U * V)) : PowerDecay (V * U) := by
  have he (n : ℕ) : (V * U) ^ (n+1) = V * (U * V) ^ n * U := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [he]
  simpa using (h.const_mul V).mul_const U

theorem PowerDecay.change {M U V : Matrix ι ι ℝ} (h : PowerDecay M) (hu : U * V = 1)
    (hv : V * U = 1) : PowerDecay (U * M * V) := by
  have he (n : ℕ) : (U * M * V) ^ n = U * M ^ n * V := by
    induction n with
    | zero => simp [hu]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ, Matrix.mul_assoc, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hv]
      simp [Matrix.mul_assoc]
  unfold PowerDecay
  simp only [he]
  simpa using (h.const_mul U).mul_const V

def repeatWord (w : List α) (n : ℕ) := (List.replicate n w).flatten

theorem repeatWord_add (w : List α) (m n : ℕ) :
    repeatWord w (m+n) = repeatWord w m ++ repeatWord w n := by
  simp only [repeatWord, List.replicate_add, List.flatten_append]

theorem repeatWord_prod (A : α → Matrix ι ι ℝ) (w : List α) (n : ℕ) :
    wordProd A (repeatWord w n) = wordProd A w ^ n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => rw [repeatWord_add, wordProd_append, ih, pow_succ']; simp [repeatWord]

theorem parallel_decay (A : α → Matrix ι ι ℝ) (B : α → Matrix κ κ ℝ) {C : ℝ}
    (ha : AllDecay A) (hb : ProductBound B C) : AllDecay (parallel A B) := by
  intro w hw
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp (ha w hw)).mul_const C
  have ht := h.const_mul (Fintype.card (ι × κ) : ℝ)
  simp only [zero_mul, mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [← repeatWord_prod, parallel_word, repeatWord_prod]
  exact (tensor_upper _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)) (by positivity))

end StrictStability

