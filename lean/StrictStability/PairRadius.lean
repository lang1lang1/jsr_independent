module

public import StrictStability.PairPaths

@[expose] public section

/-! Boundedness and stability under the two-generator encoding. -/

open Filter StrictStability.Weighted
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem stable_iff_tail [Fintype α] [Nonempty α] (A : α → Matrix ι ι ℝ) :
    jsr A < 1 ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ w : List α, N ≤ w.length → ‖wordProd A w‖ ≤ ε := by
  constructor
  · intro h ε hε
    obtain ⟨N, hn⟩ := eventually_atTop.mp ((maxNorm_tendsto_zero A h).eventually (gt_mem_nhds hε))
    exact ⟨N, fun w hw => (le_maxNorm A w).trans (le_of_lt (hn _ hw))⟩
  · intro h
    obtain ⟨N, hn⟩ := h (1/2) (by norm_num)
    obtain ⟨w, hw, he⟩ := maxNorm_attained A (N+1)
    rw [jsr_lt_one_iff]
    exact ⟨N+1, by omega, he.le.trans_lt ((hn w (by omega)).trans_lt (by norm_num))⟩

namespace PairCode
variable [Nonempty ι] {k : ℕ} (G : M ι) (H : Fin k → M ι)

theorem binary_bound {B D : ℝ} (h1 : 1 ≤ B) (hg : ‖G‖ ≤ B) (hh : ∀ e, ‖H e‖ ≤ B)
    (hd : 0 ≤ D) {N : ℕ} (hv : ∀ v, N ≤ v.length → ‖wordProd (family G H) v‖ ≤ D)
    (w : List Bool) (hw : N = 0 ∨ (k+3) * (N+2) ≤ w.length) :
    ‖wordProd (pair G H) w‖ ≤ Fintype.card (State k × ι) * (B * D * B) := by
  have hb : 0 ≤ B := zero_le_one.trans h1
  unfold pair
  rw [word_matrix]
  apply norm_matrix_le _ (by positivity)
  intro p
  rcases decompose G H w p with hz | ⟨v, L, R, hl, hr, he, hn⟩
  · rw [hz, norm_zero]; positivity
  have hL : ‖L‖ ≤ B := by
    rcases hl with rfl | rfl
    · simpa using h1
    · exact hg
  have hR : ‖R‖ ≤ B := by
    rcases hr with rfl | ⟨e, rfl⟩
    · simpa using h1
    · exact hh e
  have hN : N ≤ v.length := by
    rcases hw with rfl | hw
    · exact Nat.zero_le _
    have := Nat.le_of_mul_le_mul_left (hw.trans hn) (by omega : 0 < k+3)
    omega
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hL (hv v hN) (norm_nonneg _) hb)) hR (norm_nonneg _) (by positivity))

theorem bounded {B D : ℝ} (h1 : 1 ≤ B) (hg : ‖G‖ ≤ B) (hh : ∀ e, ‖H e‖ ≤ B)
    (hd : 0 ≤ D) (hv : ProductBound (family G H) D) :
    ProductBound (pair G H) (Fintype.card (State k × ι) * (B * D * B)) :=
  fun w => binary_bound G H h1 hg hh hd (N := 0) (fun v _ => hv v) w (.inl rfl)

omit [Nonempty ι] in
theorem return_bound (v : List (Fin k)) :
    ‖wordProd (family G H) v‖ ≤ Fintype.card ι * ‖wordProd (pair G H) (v.flatMap code)‖ := by
  unfold pair
  rw [word_matrix]
  simpa only [run_codes] using norm_weight_le (run (step G H) (v.flatMap code)) hub

variable [NeZero k]

theorem stable_iff : jsr (pair G H) < 1 ↔ jsr (family G H) < 1 := by
  rw [stable_iff_tail, stable_iff_tail]
  constructor
  · intro h ε hε
    obtain ⟨N, hn⟩ := h (ε / (Fintype.card ι + 1 : ℝ)) (by positivity)
    refine ⟨N, fun v hv => (return_bound G H v).trans ?_⟩
    have hle := hn _ (hv.trans (codes_length v))
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
      ((le_div_iff₀' (by positivity)).mp hle)
  · intro h ε hε
    let B := max 1 (max ‖G‖ (Finset.univ.sup' Finset.univ_nonempty fun i => ‖H i‖))
    have h1 : 1 ≤ B := le_max_left _ _
    have hb := zero_lt_one.trans_le h1
    have hg : ‖G‖ ≤ B := (le_max_left ..).trans (le_max_right ..)
    have hh (e : Fin k) : ‖H e‖ ≤ B := (Finset.le_sup' (fun i => ‖H i‖) (Finset.mem_univ e)).trans
      ((le_max_right ..).trans (le_max_right ..))
    let C : ℝ := Fintype.card (State k × ι)
    have hc : 0 ≤ C := by unfold C; positivity
    let D := ε / ((C+1) * B * B)
    have hd : 0 < D := by unfold D; positivity
    obtain ⟨N, hn⟩ := h D hd
    refine ⟨(k+3) * (N+2), fun w hw => (binary_bound G H h1 hg hh hd.le hn w (.inr hw)).trans ?_⟩
    calc
      C * (B * D * B) ≤ (C+1) * (B * D * B) := by gcongr; linarith
      _ = D * ((C+1) * B * B) := by ring
      _ = ε := div_mul_cancel₀ _ (by positivity)

theorem critical_iff {B D : ℝ} (h1 : 1 ≤ B) (hg : ‖G‖ ≤ B) (hh : ∀ e, ‖H e‖ ≤ B)
    (hd : 0 < D) (hv : ProductBound (family G H) D) :
    jsr (pair G H) = 1 ↔ jsr (family G H) = 1 := by
  have hp := bounded G H h1 hg hh hd.le hv
  have hp' : jsr (pair G H) ≤ 1 := jsr_le_one_of_bounded _ (D := _ + 1)
    (by have hb := zero_lt_one.trans_le h1; positivity)
    (fun w => (hp w).trans (le_add_of_nonneg_right zero_le_one))
  have he := jsr_le_one_of_bounded _ hd hv
  have hs := stable_iff G H
  exact ⟨fun h => le_antisymm he (le_of_not_gt fun h' => (hs.mpr h').ne h),
    fun h => le_antisymm hp' (le_of_not_gt fun h' => (hs.mp h').ne h)⟩

end PairCode
end StrictStability
