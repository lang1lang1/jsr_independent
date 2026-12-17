module

public import StrictStability.Emission

@[expose] public section

/-! Matrix units enforce the incidences of a two-sided path. -/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {α V T : Type*} (src dst : α → V)

def Joins (x : ℤ → α) := ∀ i, dst (x i) = src (x (i+1))

def Admissible (f : T → α → List Bool) (x : ℤ → α) : Prop :=
  Joins src dst x ∧ ∀ j, ∃ y, Emits (f j) x y ∧ Fold.Paperfolding y

structure SymbolicReader (f : T → α → List Bool) (mark : α → Bool) (S : ℕ → Prop) : Prop where
  nonempty : ∀ j a, 0 < (f j a).length
  sound : ∀ x, Admissible src dst f x → Clock.ReaderMarks S (mark ∘ x)
  blank : ∃ x, Admissible src dst f x ∧ mark ∘ x = fun _ => false
  realize : ∀ n, 0 < n → S n → ∃ (x : ℤ → α) (a : ℤ), Admissible src dst f x ∧
    ∀ j, mark (x j) = true ↔ ((4^n : ℕ) : ℤ) ∣ j-a

variable [DecidableEq V]
def incidence (a : α) : Matrix V V ℝ := Matrix.single (dst a) (src a) 1

variable [Fintype V]

theorem incidence_form (w : List α) :
    wordProd (incidence src dst) w = 1 ∨ wordProd (incidence src dst) w = 0 ∨
    ∃ i j, wordProd (incidence src dst) w = Matrix.single i j 1 := by
  induction w with
  | nil => exact .inl rfl
  | cons a w ih =>
    change wordProd _ ([a] ++ w) = _ ∨ wordProd _ ([a] ++ w) = _ ∨ ∃ i j, wordProd _ ([a] ++ w) = _
    simp only [wordProd_append, show wordProd (incidence src dst) [a] = incidence src dst a by simp [wordProd]]
    rcases ih with h | h | ⟨i, j, h⟩
    · exact .inr (.inr ⟨dst a, src a, by rw [h, one_mul]; rfl⟩)
    · exact .inr (.inl (by rw [h, zero_mul]))
    · by_cases he : j = dst a
      · exact .inr (.inr ⟨i, src a, by simp [h, he, incidence]⟩)
      · exact .inr (.inl (by simp [h, incidence, he]))

variable [Nonempty V]

omit [Nonempty V] in
theorem incidence_bounded : ProductBound (incidence src dst) (Fintype.card V) := by
  intro w
  have ha : ‖wordProd (incidence src dst) w‖ ≤ (Fintype.card V : ℝ) * 1 := by
    apply opNorm_le_card _ zero_le_one
    intro i j
    rcases incidence_form src dst w with h | h | ⟨a,b,h⟩
    · rw [h, Matrix.one_apply]; split <;> simp
    · simp [h]
    · rw [h, Matrix.single_apply]; split <;> simp
  simpa using ha

omit [Nonempty V] in
theorem joined_block {x : ℤ → α} (h : Joins src dst x) (i : ℤ) (n : ℕ) :
    wordProd (incidence src dst) (block x i (n+1)) = Matrix.single (dst (x (i+n))) (src (x i)) 1 := by
  have hstep (j : ℤ) : block x j 1 = [x j] := by simp [block, List.ofFn_succ]
  induction n with
  | zero => simp [hstep, wordProd, incidence]
  | succ n ih =>
    rw [block_add, wordProd_append, ih, hstep]
    have he : wordProd (incidence src dst) [x (i+↑(n+1 : ℕ))] = incidence src dst (x (i+↑(n+1 : ℕ))) :=
      by simp [wordProd]
    rw [he, incidence, Nat.cast_succ, ← add_assoc, h (i+n)]
    simp

theorem incidence_iff (x : ℤ → α) : Extremal (incidence src dst) x ↔ Joins src dst x := by
  constructor
  · rintro ⟨c, hc, hl⟩ i
    by_contra h
    have hz : wordProd (incidence src dst) (block x i 2) = 0 := by
      simp [block, List.ofFn_succ, wordProd, incidence, Ne.symm h]
    have he := hl i 2
    rw [hz, norm_zero] at he
    exact hc.not_ge he
  · intro h
    refine ⟨1, zero_lt_one, fun i n => ?_⟩
    cases n with
    | zero => simp [block]
    | succ n =>
      rw [joined_block src dst h]
      simpa using entry_norm_le (Matrix.single (dst (x (i+n))) (src (x i)) (1 : ℝ))
        (dst (x (i+n))) (src (x i))

end StrictStability
