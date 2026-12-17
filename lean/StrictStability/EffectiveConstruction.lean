module

public import StrictStability.EffectiveClock
public import StrictStability.UniversalReader

@[expose] public section

/-! Uniform construction from an index of a partial recursive function. -/
noncomputable section
namespace StrictStability.Universal
open Matrix Marked

private theorem encode_matrix {d : ℕ} (F : ℕ → Square d ℝ)
    (h : ∀ i j, Effective fun e => F e i j) :
    ∃ M : ℕ → Square d Fraction, (∀ i j, Primrec fun e => M e i j) ∧
      (∀ e i j, 0 < (M e i j).2.2) ∧ ∀ e i j, (value (M e i j):ℝ) = F e i j := by
  choose m hm he using fun i j => (h i j).encode
  exact ⟨fun e => Matrix.of fun i j => m i j e,hm,fun e i j => (he i j e).1,fun e i j => (he i j e).2⟩

private theorem serialize_three {d : ℕ} (A B C : ℕ → Square d Fraction)
    (ha : ∀ i j, Primrec fun e => A e i j) (hb : ∀ i j, Primrec fun e => B e i j)
    (hc : ∀ i j, Primrec fun e => C e i j) : Primrec fun e => serialize ![A e, B e, C e] := by
  refine primrec_writeInput.comp (g := fun e => raw ![A e, B e, C e]) ?_
  refine Primrec.pair (Primrec.const d) ?_
  refine Primrec.list_ofFn (f := fun l e => rows (![A e,B e,C e] l)) fun l => ?_
  refine Primrec.list_ofFn (f := fun i e => List.ofFn fun j => (![A e,B e,C e] l) i j) fun i => ?_
  refine Primrec.list_ofFn (f := fun j e => (![A e,B e,C e] l) i j) fun j => ?_
  fin_cases l
  · exact ha i j
  · exact hb i j
  · exact hc i j

private theorem coefficients {k d : ℕ} {ι : Type} [DecidableEq ι]
    (f : Fin d ≃ Space k ι) (D : ℕ → Fin k → Matrix ι ι ℝ) (m : Fin k → Bool)
    (hq : ∀ i a b, Effective fun e => D e i a b) :
    ∃ M : ℕ → Fin 3 → Square d Fraction, (Primrec fun e => serialize (M e)) ∧
      (∀ e l i j, 0 < (M e l i j).2.2) ∧ ∀ e t,
        realPair ((M e 0).map value) ((M e 1).map value) ((M e 2).map value) t =
          fun bit => (Marked.binary (D e) m t bit).submatrix f f := by
  let W := fun (t : ℝ) (bit : Bool) (e : ℕ) => (Marked.binary (D e) m t bit).submatrix f f
  have h₀ (bit i j) : Effective fun e => W 0 bit e i j := by
    simpa only [W,Matrix.submatrix_apply,Rat.cast_zero] using effective_binary D m hq 0 bit (f i) (f j)
  have h₁ (i j) : Effective fun e => W 1 true e i j := by
    simpa only [W,Matrix.submatrix_apply,Rat.cast_one] using effective_binary D m hq 1 true (f i) (f j)
  obtain ⟨A,pa,da,ha⟩ := encode_matrix (W 0 false) (h₀ false)
  obtain ⟨B,pb,db,hb⟩ := encode_matrix (W 0 true) (h₀ true)
  obtain ⟨C,pc,dc,hc⟩ := encode_matrix (fun e => W 1 true e - W 0 true e)
    (fun i j => (h₁ i j).sub (h₀ true i j))
  refine ⟨fun e => ![A e,B e,C e], serialize_three A B C pa pb pc,?_,?_⟩
  · intro e l i j
    fin_cases l
    · exact da e i j
    · exact db e i j
    · exact dc e i j
  · intro e t
    funext bit
    change realPair ((A e).map value) ((B e).map value) ((C e).map value) t bit = _
    cases bit with
    | false =>
      have hfix : Marked.binary (D e) m t false = Marked.binary (D e) m 0 false := PairCode.fixed _ _ _ _
      ext i j; rw [hfix]; exact ha e i j
    | true =>
      ext i j
      simp only [realPair,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,hb,hc,W,
        Matrix.sub_apply,Matrix.submatrix_apply,Marked.affine (D e) m t]

/-- One dimension, one nilpotence exponent, and primitive recursive binary output.
The input is the index of a program halting precisely on the complement. -/
theorem effective_construction :
    ∃ (d h : ℕ) (_ : NeZero d) (M : ℕ → Fin 3 → Square d Fraction), 0 < h ∧
      (Primrec fun e => serialize (M e)) ∧ (∀ e l i j, 0 < (M e l i j).2.2) ∧
      ∀ e, let A := (M e 0).map value
           let B := (M e 1).map value
           let C := (M e 2).map value
           Structural A B C (Accept e) ∧ ∀ t, realPair A B C t false ^ h = 0 := by
  obtain ⟨k,d,hk,hd,D,m,b,hq,hr⟩ := universal_reader
  let F := fun e => Marked.returns D m (select e)
  let ι := Fin d × Fin 5
  let f := (Fintype.equivFin (Space k ι)).symm
  obtain ⟨M,hM,hden,he⟩ := coefficients f F b (effective_returns D m hq)
  refine ⟨_,k+1,⟨Fintype.card_pos.ne'⟩,M,Nat.succ_pos _,hM,hden,fun e => ?_⟩
  obtain ⟨hn,⟨P,hP,hb⟩,ha,hs⟩ := hr e
  refine ⟨Marked.structural_of_coefficients (F e) b hn hP hb ha hs f (he e),fun t => ?_⟩
  rw [he e t]
  let X := Marked.binary (F e) b t false
  have hp (n : ℕ) : X.submatrix f f ^ n = (X ^ n).submatrix f f := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,ih,submatrix_mul_equiv]
  change X.submatrix f f ^ (k+1) = 0
  rw [hp,show X ^ (k+1) = 0 from PairCode.shift_nilpotent _ _ (NeZero.pos k)]
  rfl

end StrictStability.Universal
