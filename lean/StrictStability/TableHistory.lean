module

public import StrictStability.Table

@[expose] public section

namespace StrictStability.Table

variable {D : Type}

/-- The history tracks are a pair of local child constraints. -/
structure History (a h : ℕ → D) : Prop where
  even : ∀ j, h (2*j) = h j
  odd : ∀ j, h (2*j+1) = a j

/-- Site in row `r` holding the `i`-th output. -/
def site : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, i => if i < 2^r then 2 * site r i else 2 * i + 1

theorem site_bounds (r i : ℕ) (hi : i < 2^r) : 2^r ≤ site r i ∧ site r i < 2^(r+1) := by
  induction r with
  | zero => decide +revert
  | succ r ih =>
    rw [site]
    simp only [pow_succ] at hi ⊢
    split
    · rename_i he
      have := ih he
      rw [pow_succ] at this
      omega
    · omega

theorem site_decode {a h : ℕ → D} (hh : History a h) (r i : ℕ) (hi : i < 2^r) :
    h (site r i) = a i := by
  induction r with
  | zero =>
    rw [show i = 0 by simpa using hi]
    exact hh.odd 0
  | succ r ih =>
    rw [site]
    split
    · rename_i he
      exact (hh.even _).trans (ih he)
    · exact hh.odd _

theorem site_unique (r j : ℕ) (hl : 2^r ≤ j) (hu : j < 2^(r+1)) :
    ∃! i, i < 2^r ∧ site r i = j := by
  induction r generalizing j with
  | zero =>
    simp only [pow_zero] at hl hu
    refine ⟨0, ⟨by decide, by rw [site]; omega⟩, ?_⟩
    rintro i ⟨hi, _⟩; simpa using hi
  | succ r ih =>
    simp only [pow_succ] at hl hu ⊢
    by_cases he : j % 2 = 0
    · obtain ⟨i, ⟨hi, hsi⟩, huniq⟩ := ih (j/2) (by omega) (by rw [pow_succ]; omega)
      refine ⟨i, ⟨by omega, by rw [site, ite_eq_left hi]; omega⟩, ?_⟩
      rintro k ⟨_, hk⟩
      rw [site] at hk
      split at hk
      · exact huniq _ ⟨by assumption, by omega⟩
      · omega
    · refine ⟨j/2, ⟨by omega, by rw [site]; split <;> omega⟩, ?_⟩
      rintro k ⟨_, hk⟩
      rw [site] at hk
      split at hk <;> omega

/-- Prefix checking by a finite stage. An enumerated word is tested only once it fits. -/
def Detected (enumerated : ℕ → List D → Prop) (a : ℕ → D) (w : ℕ) : Prop :=
  ∃ s ≤ w, ∃ l ≤ w, enumerated s (List.ofFn fun i : Fin l => a i)

theorem reload_detection (enumerated : ℕ → List D → Prop) (a : ℕ → D) (loads : ℕ → Prop)
    (hu : ∀ n, ∃ w, loads w ∧ n ≤ w) :
    (∀ w, loads w → ¬ Detected enumerated a w) ↔
      ∀ l s, ¬ enumerated s (List.ofFn fun i : Fin l => a i) := by
  constructor
  · intro h l s he
    obtain ⟨w, hw, hbig⟩ := hu (max l s)
    exact h w hw ⟨s, le_trans (le_max_right _ _) hbig, l, le_trans (le_max_left _ _) hbig, he⟩
  · rintro h _ _ ⟨s, _, l, _, he⟩
    exact h l s he

/-- At every ordinary update the fresh blank stays strictly beyond the head. -/
theorem head_before_blank (head : ℕ → ℕ) (width : ℕ) (h0 : head 0 < width)
    (hm : ∀ i, head (i+1) ≤ head i + 1) (n : ℕ) : head n < width + n := by
  induction n with
  | zero => exact h0
  | succ n ih => have := hm n; omega

end StrictStability.Table

