module

public import StrictStability.StructuralReader

@[expose] public section

/-! A single rational affine pair on the full real interval, including the endpoint zero. -/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability

variable {d : ℕ} (A B C : Square d ℚ)

def realPair (t : ℝ) : Bool → Square d ℝ
  | false => A.map (fun q => (q : ℝ))
  | true => B.map (fun q => (q : ℝ)) + t • C.map (fun q => (q : ℝ))

/-- Uniform product bounds, individual strict Schur stability and the exact critical parameters. -/
structure Structural (S : ℕ → Prop) : Prop where
  nonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∀ b i j, 0 ≤ realPair A B C t b i j
  nilpotent : ∃ h : ℕ, 0 < h ∧ ∀ t : ℝ, realPair A B C t false ^ h = 0
  square_zero : ∀ t : ℝ, realPair A B C t true ^ 2 = 0
  bounded : ∃ P : ℝ, 1 ≤ P ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ProductBound (realPair A B C t) P
  schur : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∀ w : List Bool, w ≠ [] → StrictlySchur (wordProd (realPair A B C t) w)
  critical : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → jsr (realPair A B C t) ≤ 1 ∧
    (jsr (realPair A B C t) = 1 ↔ t = 0 ∨ ∃ n : ℕ, 0 < n ∧ S n ∧ t = (1/2 : ℝ)^(4^n : ℕ))

private theorem radius_realPair (t : ℚ) :
    radius (pencil ![A,B] ![0,C] t) = jsr (realPair A B C t) := by
  apply jsr_range_eq
  let f := fun i => ((pencil ![A,B] ![0,C] t) i).map (fun q => (q : ℝ))
  have h0 : f 0 = realPair A B C t false := by ext; simp [f, pencil, realPair]
  have h1 : f 1 = realPair A B C t true := by ext; simp [f, pencil, realPair]
  change Set.range f = _
  ext X
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨false,h0.symm⟩
    · exact ⟨true,h1.symm⟩
  · rintro ⟨(_ | _),rfl⟩
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩

variable {A B C} {S : ℕ → Prop}

theorem Structural.realizes (h : Structural A B C S) : Realizes A B C S := by
  intro t ht hu
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hu' : (t : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hu
  dsimp only
  rw [radius_realPair]
  obtain ⟨hle, he⟩ := h.critical _ ht'.le hu'
  refine ⟨hle, he.trans ?_⟩
  rw [or_iff_right ht'.ne']
  apply exists_congr
  intro n
  have hv : ((parameter n : ℚ) : ℝ) = (1/2 : ℝ)^(4^n : ℕ) := by simp [parameter]
  rw [← hv, Rat.cast_inj]

section Reindex
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem reindex_pow (M : Matrix ι ι ℝ) (e : κ ≃ ι) (n : ℕ) :
    (M.submatrix e e) ^ n = (M ^ n).submatrix e e := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, submatrix_mul_equiv]

theorem PowerDecay.reindex {M : Matrix ι ι ℝ} (h : PowerDecay M) (e : κ ≃ ι) :
    PowerDecay (M.submatrix e e) := by
  unfold PowerDecay
  simp only [reindex_pow]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (e i)) (e j)

end Reindex

namespace Marked
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {k : ℕ} [NeZero k]
  (D : Fin k → Matrix ι ι ℝ) (mark : Fin k → Bool)

omit [Fintype ι] [Nonempty ι] [NeZero k] in
private theorem real_coefficients (hD : ∀ i, RationalEntries (D i)) (e : Fin d ≃ Space k ι) :
    ∃ A B C : Square d ℚ, ∀ t : ℝ, realPair A B C t = fun b => (binary D mark t b).submatrix e e := by
  have h0 (b) : RationalEntries (binary D mark 0 b) := by simpa using rational D mark hD 0 b
  have h1 : RationalEntries (binary D mark 1 true) := by simpa using rational D mark hD 1 true
  choose a ha using h0 false
  choose b hb using h0 true
  choose c hc using h1.sub (h0 true)
  refine ⟨Matrix.of (fun i j => a (e i) (e j)), Matrix.of (fun i j => b (e i) (e j)),
    Matrix.of (fun i j => c (e i) (e j)), fun t => ?_⟩
  funext bit
  cases bit with
  | false =>
    have hfix : binary D mark t false = binary D mark 0 false := PairCode.fixed _ _ _ _
    ext i j
    simp [realPair, ha, hfix]
  | true =>
    ext i j
    simp [realPair, hb, hc, affine D mark t]

theorem structural_of_coefficients (hn : ∀ e i j, 0 ≤ D e i j)
    {K : ℝ} (hk : 0 < K) (hb : ProductBound D K) (ha : AllDecay D) (hr : Reads D mark S)
    (e : Fin d ≃ Space k ι)
    (he : ∀ t : ℝ, realPair A B C t = fun b => (binary D mark t b).submatrix e e) :
    Structural A B C S := by
  obtain ⟨P, hp, hP⟩ := binary_bounded D mark hk hb
  refine ⟨?_, ⟨k+1, by omega, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht hu b i j
    rw [he]
    exact nonnegative D mark hn ht hu b _ _
  · intro t
    rw [he, reindex_pow, binary, PairCode.shift_nilpotent _ _ (NeZero.pos k)]
    rfl
  · intro t
    rw [he, reindex_pow, binary, PairCode.square_zero]
    rfl
  · refine ⟨max 1 (Fintype.card (Fin d) * P), le_max_left .., ?_⟩
    intro t ht hu w
    rw [he, word_submatrix]
    exact (submatrix_bound _ _).trans ((mul_le_mul_of_nonneg_left (hP t ht hu w)
      (Nat.cast_nonneg _)).trans (le_max_right ..))
  · intro t ht hu w hw
    rw [he, word_submatrix]
    exact ((binary_decay D mark hk hb ha ht hu w hw).reindex e).strictlySchur
  · intro t ht hu
    rw [he]
    have h := reindex_critical _ e (zero_lt_one.trans_le hp) (hP t ht hu)
    exact ⟨h.1, h.2.trans (binary_critical D mark hk hb hr ht hu).2⟩

theorem structural (hq : ∀ i, RationalEntries (D i)) (hn : ∀ e i j, 0 ≤ D e i j)
    {K : ℝ} (hk : 0 < K) (hb : ProductBound D K) (ha : AllDecay D) (hr : Reads D mark S) :
    ∃ A B C : Square (Fintype.card (Space k ι)) ℚ, Structural A B C S := by
  let e := (Fintype.equivFin (Space k ι)).symm
  obtain ⟨A,B,C,he⟩ := real_coefficients D mark hq e
  exact ⟨A,B,C,structural_of_coefficients D mark hn hk hb ha hr e he⟩

end Marked

variable {α V T ι : Type} [Fintype α] [Fintype V] [Nonempty V] [DecidableEq V] [Fintype T]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : Bool → Matrix ι ι ℝ}
  {src dst : α → V} {f : T → α → List Bool} {mark : α → Bool}

theorem SymbolicReader.structural (h : SymbolicReader src dst f mark S)
    (hp : Recognizes F Fold.Paperfolding) :
    ∃ (n : ℕ) (_ : NeZero n) (X Y Z : Square n ℚ), Structural X Y Z S := by
  obtain ⟨k,d,hk,hd,D,m,hq,hn,⟨K,hK,hb⟩,ha,hr⟩ := h.decaying_matrices hp
  exact ⟨_, ⟨Fintype.card_pos.ne'⟩, Marked.structural D m hq hn hK hb ha hr⟩

/-- The full real-parameter assertion, with a uniform bound and both nilpotence identities. -/
def StructuralConstruction : Prop :=
  ∀ S : ℕ → Prop, (REPred fun n => ¬ S n) →
    ∃ (d : ℕ) (_ : NeZero d) (A B C : Square d ℚ), Structural A B C S

theorem structural_of_symbolic (fold : FoldingRepresentation)
    (reader : ∀ S : ℕ → Prop, (REPred fun n => ¬ S n) → HasSymbolicReader S) :
    StructuralConstruction := by
  classical
  obtain ⟨F,hF⟩ := fold
  intro S hs
  obtain ⟨α,V,T,hα,hV,hv,hT,src,dst,f,mark,h⟩ := reader S hs
  exact h.structural hF

theorem StructuralConstruction.construction (h : StructuralConstruction) : Construction := by
  intro S hs
  obtain ⟨d,hd,X,Y,Z,hX⟩ := h S hs
  exact ⟨d,hd,X,Y,Z,hX.realizes⟩

/-- One fixed triple simultaneously has the structural properties and completeness on all intervals. -/
theorem fixed_structural_complete (h : StructuralConstruction) :
    ∃ (d : ℕ) (_ : NeZero d) (A B C : Square d ℚ), Structural A B C diverges ∧
      ∀ δ : ℚ, 0 < δ → δ ≤ 1/2 → SigmaOneComplete (StableOn A B C δ) := by
  obtain ⟨d,hd,X,Y,Z,hX⟩ := h diverges diverges_complement_re
  exact ⟨d,hd,X,Y,Z,hX,fun _ hδ _ => complete_on_interval X Y Z hX.realizes hδ⟩

theorem structural_reduction (fold : FoldingRepresentation)
    (reader : ∀ S : ℕ → Prop, (REPred fun n => ¬ S n) → HasSymbolicReader S) :
    StructuralConstruction ∧ ¬ OP00162 ∧
    ∃ (d : ℕ) (_ : NeZero d) (A B C : Square d ℚ), Structural A B C diverges ∧
      ∀ δ : ℚ, 0 < δ → δ ≤ 1/2 → SigmaOneComplete (StableOn A B C δ) := by
  have h := structural_of_symbolic fold reader
  exact ⟨h, negative_of_construction h.construction, fixed_structural_complete h⟩

end StrictStability
