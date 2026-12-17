module

public import StrictStability.Witness

@[expose] public section

/-! Pointwise stability for all switching laws and the joint spectral radius. -/

open Filter Topology Matrix Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] (A : α → Matrix ι ι ℝ)

def switchedProduct (σ : ℕ → α) (n : ℕ) := wordProd A (List.ofFn fun j : Fin n => σ j.val)

def switchedState (σ : ℕ → α) (v : EuclideanSpace ℝ ι) (n : ℕ) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (switchedProduct A σ n) v

@[simp] theorem switchedState_zero (σ : ℕ → α) (v : EuclideanSpace ℝ ι) :
    switchedState A σ v 0 = v := by simp [switchedState, switchedProduct]

theorem switchedState_succ (σ : ℕ → α) (v : EuclideanSpace ℝ ι) (n : ℕ) :
    switchedState A σ v (n+1) = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (A (σ n))
      (switchedState A σ v n) := by
  unfold switchedState switchedProduct
  rw [List.ofFn_succ', List.concat_eq_append, wordProd_append]
  simp [wordProd]

private theorem switchedProduct_tendsto (σ : ℕ → α)
    (h : ∀ v, Tendsto (switchedState A σ v) atTop (𝓝 0)) :
    Tendsto (switchedProduct A σ) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have he : v.ofLp = Pi.single j 1 := PiLp.ofLp_single 2 j 1
  have ht := ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).tendsto 0).comp (h v)
  simpa [Function.comp_def, switchedState, Matrix.ofLp_toEuclideanCLM, he, Matrix.mulVec_single_one] using ht

variable [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- The open sets of laws that contract by time `n` cover the compact shift space. -/
private theorem contraction_prefix (h : ∀ σ, Tendsto (switchedProduct A σ) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ σ, ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ‖switchedProduct A σ n‖ < 1 := by
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  let U : ℕ → Set (ℕ → α) := fun n => {σ | 0 < n ∧ ‖switchedProduct A σ n‖ < 1}
  have ho (n : ℕ) : IsOpen (U n) := by
    let f : (ℕ → α) → Fin n → α := fun σ j => σ j.val
    have hf : Continuous f := continuous_pi fun _ => continuous_apply _
    exact (isOpen_discrete {v : Fin n → α | 0 < n ∧ ‖wordProd A (List.ofFn v)‖ < 1}).preimage hf
  have hcov : univ ⊆ ⋃ n, U n := by
    intro σ _
    obtain ⟨n, hn⟩ := ((eventually_gt_atTop 0).and
      (NormedAddGroup.tendsto_nhds_zero.mp (h σ) 1 zero_lt_one)).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨F, hf⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  obtain ⟨N, hN⟩ := F.finite_toSet.bddAbove
  refine ⟨N, fun σ => ?_⟩
  obtain ⟨n, hn, hn₀, hn'⟩ := mem_iUnion₂.mp (hf (mem_univ σ))
  exact ⟨n, hn₀, hN hn, hn'⟩

private theorem bounded_of_pointwise (h : ∀ σ, Tendsto (switchedProduct A σ) atTop (𝓝 0)) :
    ∃ D, 1 ≤ D ∧ ProductBound A D := by
  obtain ⟨N, hN⟩ := contraction_prefix A h
  obtain ⟨D, hD⟩ := ((Set.finite_Iic N).image (maxNorm A)).bddAbove
  refine ⟨max 1 D, le_max_left .., ?_⟩
  intro w
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    by_cases hw : w.length ≤ N
    · exact (le_maxNorm A w).trans ((hD (mem_image_of_mem _ hw)).trans (le_max_right ..))
    let σ : ℕ → α := fun i => w[i]?.getD (Classical.arbitrary α)
    obtain ⟨n, hn, hn', he⟩ := hN σ
    have hw' : n ≤ w.length := by omega
    have hp : List.ofFn (fun j : Fin n => σ j.val) = w.take n := by
      apply List.ext_getElem
      · simp [hw']
      · intro i hi hi'
        have hin : i < w.length := by simp at hi; omega
        simp [σ, hin]
    rw [switchedProduct, hp] at he
    have hlt : (w.drop n).length < w.length := by rw [List.length_drop]; omega
    rw [← List.take_append_drop n w, wordProd_append]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he.le).trans (ih _ hlt))

theorem stable_iff_switching : jsr A < 1 ↔ ∀ (σ : ℕ → α) (v : EuclideanSpace ℝ ι),
    Tendsto (switchedState A σ v) atTop (𝓝 0) := by
  constructor
  · intro ha σ v
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (maxNorm_tendsto_zero A ha).mul_const ‖v‖
    rw [zero_mul] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    have hm : ‖switchedProduct A σ n‖ ≤ maxNorm A n := by
      simpa [switchedProduct] using le_maxNorm A (List.ofFn fun j : Fin n => σ j.val)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  · intro h
    have ht := fun σ => switchedProduct_tendsto A σ (h σ)
    obtain ⟨D, hd, hb⟩ := bounded_of_pointwise A ht
    have hd' := zero_lt_one.trans_le hd
    refine (jsr_le_one_of_bounded A hd' hb).lt_of_ne fun he => ?_
    obtain ⟨x, hx, _⟩ := critical_witness A hd hb he
    let σ : ℕ → α := fun j => x j
    obtain ⟨n, hn⟩ := (NormedAddGroup.tendsto_nhds_zero.mp (ht σ) (1 / D^2) (by positivity)).exists
    exact hn.not_ge (by simpa [block, switchedProduct, σ] using hx 0 n)

end StrictStability


