module

public import StrictStability.Incidence

@[expose] public section

/-! A finite family of variable-length paperfolding tracks and a vertex factor. -/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace StrictStability

variable {α ι κ V T : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

structure Recognizes (A : α → Matrix ι ι ℝ) (P : (ℤ → α) → Prop) : Prop where
  rational : ∀ a, RationalEntries (A a)
  nonneg : ∀ a i j, 0 ≤ A a i j
  bounded : ∃ C, 0 < C ∧ ProductBound A C
  sound : ∀ x, UniformlyRecurrent x → Extremal A x → P x
  complete : ∀ x, P x → Extremal A x

variable {A : α → Matrix ι ι ℝ} {B : α → Matrix κ κ ℝ} {P Q : (ℤ → α) → Prop}

theorem Recognizes.parallel (ha : Recognizes A P) (hb : Recognizes B Q) :
    Recognizes (StrictStability.parallel A B) (fun x => P x ∧ Q x) := by
  obtain ⟨C,hc,hc'⟩ := ha.bounded
  obtain ⟨D,hd,hd'⟩ := hb.bounded
  have he := parallel_extremal A B hc hd hc' hd'
  refine ⟨fun a => (ha.rational a).tensor (hb.rational a), ?_,
    ⟨_, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (mul_pos hc hd), parallel_bound A B hc.le hc' hd'⟩,
    fun x hr hx => ⟨ha.sound x hr ((he x).mp hx).1, hb.sound x hr ((he x).mp hx).2⟩,
    fun x hx => (he x).mpr ⟨ha.complete x hx.1, hb.complete x hx.2⟩⟩
  rintro a ⟨i,k⟩ ⟨j,l⟩
  exact mul_nonneg (ha.nonneg a i j) (hb.nonneg a k l)

omit [Nonempty ι] in
theorem RationalEntries.word (ha : ∀ a, RationalEntries (A a)) (w : List α) :
    RationalEntries (wordProd A w) := by
  induction w with
  | nil => exact .one
  | cons a w ih =>
    have he : wordProd A (a::w) = wordProd A w * A a := by simp [wordProd]
    rw [he]
    exact ih.mul (ha a)

omit [Nonempty ι] in
theorem word_nonneg (ha : ∀ a i j, 0 ≤ A a i j) (w : List α) : ∀ i j, 0 ≤ wordProd A w i j := by
  induction w with
  | nil => intro i j; rw [wordProd_nil, Matrix.one_apply]; split <;> simp
  | cons a w ih =>
    intro i j
    have he : wordProd A (a::w) = wordProd A w * A a := by simp [wordProd]
    rw [he, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih _ _) (ha a _ _)

omit [Nonempty ι] in
theorem Recognizes.emission [Fintype α] [Nonempty α] {F : Bool → Matrix ι ι ℝ}
    (ha : Recognizes F Fold.Paperfolding) (f : α → List Bool) (hf : ∀ a, 0 < (f a).length) :
    Recognizes (emitted F f) (fun x => ∃ y, Emits f x y ∧ Fold.Paperfolding y) := by
  obtain ⟨C,hc,hb⟩ := ha.bounded
  refine ⟨fun a => RationalEntries.word ha.rational _, fun a => word_nonneg ha.nonneg _,
    ⟨C,hc,fun w => by rw [emitted_word]; exact hb _⟩, ?_, ?_⟩
  · intro x hr hx
    obtain ⟨y, he⟩ := exists_emission hf x
    exact ⟨y, he, ha.sound y (he.uniform hf hr) ((he.extremal F hf hc hb).mp hx)⟩
  · rintro x ⟨y, he, hp⟩
    exact (he.extremal F hf hc hb).mpr (ha.complete y hp)

theorem Recognizes.renumber (ha : Recognizes A P) (e : κ ≃ ι) :
    Recognizes (fun a => (A a).submatrix e e) P := by
  let B := fun a => (A a).submatrix e e
  have h₁ (w : List α) : ‖wordProd B w‖ ≤ Fintype.card κ * ‖wordProd A w‖ := by
    rw [show wordProd B w = _ from word_submatrix A e w]
    exact submatrix_bound _ _
  have h₂ (w : List α) : ‖wordProd A w‖ ≤ Fintype.card ι * ‖wordProd B w‖ := by
    have he : (wordProd B w).submatrix e.symm e.symm = wordProd A w := by
      rw [show wordProd B w = _ from word_submatrix A e w]
      ext i j
      simp
    exact he ▸ submatrix_bound (wordProd B w) e.symm
  obtain ⟨C,hc,hb⟩ := ha.bounded
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun a i j => ha.rational a _ _, fun a i j => ha.nonneg a _ _, ⟨_, mul_pos hκ hc,
      fun w => (h₁ w).trans (mul_le_mul_of_nonneg_left (hb w) hκ.le)⟩, ?_, ?_⟩
  · rintro x hr ⟨c,hc',hx⟩
    exact ha.sound x hr ⟨c / Fintype.card κ, div_pos hc' hκ,
      fun i n => (div_le_iff₀' hκ).mpr ((hx i n).trans (h₁ _))⟩
  · intro x hx
    obtain ⟨c,hc',hl⟩ := ha.complete x hx
    exact ⟨c / Fintype.card ι, div_pos hc' hι, fun i n => (div_le_iff₀' hι).mpr ((hl i n).trans (h₂ _))⟩

variable [Fintype V] [Nonempty V] [DecidableEq V] (src dst : α → V)

theorem vertex_recognizes : Recognizes (incidence src dst) (Joins src dst) := by
  refine ⟨?_, ?_, ⟨_, Nat.cast_pos.mpr Fintype.card_pos, incidence_bounded src dst⟩,
    fun x _ => (incidence_iff src dst x).mp, fun x => (incidence_iff src dst x).mpr⟩
  · intro a i j
    rw [incidence, Matrix.single_apply]
    split
    · exact ⟨1, Rat.cast_one⟩
    · exact ⟨0, Rat.cast_zero⟩
  · intro a i j
    rw [incidence, Matrix.single_apply]
    split <;> simp

variable [Fintype α] [Nonempty α] {F : Bool → Matrix ι ι ℝ}

theorem track_matrices (hp : Recognizes F Fold.Paperfolding) (f : T → α → List Bool)
    (hf : ∀ j a, 0 < (f j a).length) (s : Finset T) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J) (D : α → Matrix J J ℝ),
      Recognizes D (fun x => Joins src dst x ∧ ∀ j ∈ s, ∃ y, Emits (f j) x y ∧ Fold.Paperfolding y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨V, inferInstance, inferInstance, inferInstance, incidence src dst,
      by simpa using vertex_recognizes src dst⟩
  | @insert t s _ ih =>
    obtain ⟨J, hj, hd, hn, D, hD⟩ := ih
    refine ⟨J × ι, inferInstance, inferInstance, inferInstance, parallel D (emitted F (f t)), ?_⟩
    have h := hD.parallel (hp.emission _ (hf t))
    simpa only [Finset.forall_mem_insert, and_assoc, and_left_comm, and_comm] using h

theorem admissible_matrices [Fintype T] (hp : Recognizes F Fold.Paperfolding)
    (f : T → α → List Bool) (hf : ∀ j a, 0 < (f j a).length) :
    ∃ (d : ℕ) (_ : NeZero d) (D : α → Matrix (Fin d) (Fin d) ℝ), Recognizes D (Admissible src dst f) := by
  obtain ⟨J, hj, hd, hn, D, hD⟩ := track_matrices src dst hp f hf Finset.univ
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, ⟨Fintype.card_pos.ne'⟩, fun a => (D a).submatrix e e, ?_⟩
  unfold Admissible
  simpa using hD.renumber e

end StrictStability
