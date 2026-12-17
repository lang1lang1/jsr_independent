module

public import StrictStability.Parallel
public import StrictStability.ClockRealization
public import StrictStability.PairRadius

@[expose] public section

/-! Selecting a threshold with the clock on a bounded family of reader matrices. -/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace StrictStability

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The three symbolic properties of the marked paths used by the length test. -/
structure Reads (D : α → Matrix ι ι ℝ) (mark : α → Bool) (S : ℕ → Prop) : Prop where
  sound : ∀ x, UniformlyRecurrent x → Extremal D x → Clock.ReaderMarks S (mark ∘ x)
  blank : ∃ x, Extremal D x ∧ mark ∘ x = fun _ => false
  realize : ∀ n, 0 < n → S n → ∃ (x : ℤ → α) (a : ℤ), Extremal D x ∧
    ∀ j, mark (x j) = true ↔ ((4^n : ℕ) : ℤ) ∣ j-a

namespace Marked
variable (D : α → Matrix ι ι ℝ) (mark : α → Bool)

def clock (t : ℝ) := (fun bit => Clock.edge bit t) ∘ mark
def edges (t : ℝ) := parallel D (clock mark t)

theorem clocks_bounded : ∃ B : ℝ, 1 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ 1/2 → ProductBound (clock mark t) B := by
  obtain ⟨B, hb, h⟩ := Clock.products_bounded
  refine ⟨B, hb, fun t ht hu w => ?_⟩
  rw [clock, word_map]
  exact h t ht hu _

theorem uniform_bound {C : ℝ} (hc : 0 ≤ C) (hd : ProductBound D C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ 1/2 → ProductBound (edges D mark t) B := by
  obtain ⟨B, _, h⟩ := clocks_bounded mark
  refine ⟨max 1 (Fintype.card (ι × Fin 5) * (C * B)), le_max_left .., fun t ht hu w => ?_⟩
  exact (parallel_bound D _ hc hd (h t ht hu) w).trans (le_max_right ..)

variable [Nonempty ι] [Fintype α] [Nonempty α]

theorem critical_set {C : ℝ} (hc : 0 < C) (hd : ProductBound D C) {S : ℕ → Prop}
    (hr : Reads D mark S) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    jsr (edges D mark t) = 1 ↔ t = 0 ∨ ∃ n : ℕ, 0 < n ∧ S n ∧ t = (1/2 : ℝ)^(4^n : ℕ) := by
  obtain ⟨B, hb, h⟩ := uniform_bound D mark hc.le hd
  have hp := h t ht hu
  obtain ⟨K, hk, hk'⟩ := clocks_bounded mark
  have hs (x : ℤ → α) : Extremal (edges D mark t) x ↔
      Extremal D x ∧ Extremal (fun bit => Clock.edge bit t) (mark ∘ x) := by
    rw [edges, parallel_extremal D _ hc (zero_lt_one.trans_le hk) hd (hk' t ht hu), clock, extremal_map]
  constructor
  · intro hcrit
    rcases ht.eq_or_lt with he | ht'
    · exact .inl he.symm
    obtain ⟨x, hx, he⟩ := (critical_iff_recurrent_extremal _ hb hp).mp hcrit
    obtain ⟨hdx, hcx⟩ := (hs x).mp he
    exact .inr (Clock.threshold_of_extremal ht' hu (hx.map mark) (hr.sound _ hx hdx) hcx)
  · intro hin
    have hex : ∃ x, Extremal (edges D mark t) x := by
      rcases hin with rfl | ⟨n, hn, hnS, ht'⟩
      · obtain ⟨x, hx, he⟩ := hr.blank
        exact ⟨x, (hs x).mpr ⟨hx, he.symm ▸ Clock.zero_extremal⟩⟩
      · obtain ⟨x, a, hx, he⟩ := hr.realize n hn hnS
        exact ⟨x, (hs x).mpr ⟨hx, Clock.spacing_extremal ht hu (by positivity) ht' he⟩⟩
    obtain ⟨x, c, hc', hlow⟩ := hex
    exact critical_of_long_products _ (zero_lt_one.trans_le hb) hp hc' fun N =>
      ⟨block x 0 N, by simp, hlow _ _⟩

end Marked
end StrictStability
