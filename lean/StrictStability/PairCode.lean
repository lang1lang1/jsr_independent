module

public import StrictStability.Weighted

@[expose] public section

/-! The two-letter code. The chain has states x₀ to xₖ, followed by y₀ and y₁. -/

open Matrix StrictStability.Weighted
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.PairCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
abbrev State (k : ℕ) := Fin (k+1) ⊕ Bool
abbrev M (ι : Type*) := Matrix ι ι ℝ
abbrev hub : State k := .inr true
abbrev tail : State k := .inr false
abbrev chain (i : Fin (k+1)) : State k := .inl i

variable (G : M ι) (H : Fin k → M ι)

def step : Bool → Arrow (State k) ι
  | false, .inl i => if h : i.val < k then (chain ⟨i.val+1, by omega⟩, 1) else (hub, 0)
  | false, .inr false => (hub, 1)
  | false, .inr true => (hub, 0)
  | true, .inl i => if h : 0 < i.val then (tail, H ⟨i.val-1, by omega⟩) else (hub, 0)
  | true, .inr true => (chain 0, G)
  | true, .inr false => (hub, 0)

def pair (b : Bool) := matrix (step G H b)
def family (i : Fin k) := H i * G

omit [Fintype ι] in
theorem nonnegative (hg : ∀ i j, 0 ≤ G i j) (hh : ∀ e i j, 0 ≤ H e i j) :
    ∀ b p q, 0 ≤ pair G H b p q := by
  have h1 (i j : ι) : 0 ≤ (1 : M ι) i j := by simp [Matrix.one_apply]; split <;> simp
  rintro b ⟨p,i⟩ ⟨q,j⟩
  simp only [pair, matrix, of_apply]
  split
  · rcases q with q | (_ | _) <;> cases b <;> simp only [step] <;> (try split_ifs) <;>
      first | exact h1 _ _ | exact hg _ _ | exact hh _ _ _ | exact le_rfl
  · exact le_rfl

omit [Fintype ι] in
theorem affine (G' : M ι) (H' : Fin k → M ι) (t : ℝ) :
    pair (G + t • G') (fun i => H i + t • H' i) true =
      pair G H true + t • pair G' H' true := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rcases q with q | (_ | _) <;> simp [pair, matrix, step] <;> split_ifs <;> simp_all

omit [Fintype ι] in
theorem fixed (G' : M ι) (H' : Fin k → M ι) : pair G H false = pair G' H' false := by
  have he : step G H false = step G' H' false := by
    funext q
    rcases q with q | (_ | _) <;> rfl
  rw [pair, he, pair]

theorem square_zero : pair G H true ^ 2 = 0 := by
  rw [sq, pair, ← matrix_comp]
  ext ⟨p,i⟩ ⟨q,j⟩
  rcases q with q | (_ | _) <;> simp [matrix, Weighted.comp, step, chain, tail, hub]
  split_ifs <;> simp

theorem run_chain (i : Fin (k+1)) (n : ℕ) (hn : i.val+n ≤ k) :
    run (step G H) (List.replicate n false) (chain i) = (chain ⟨i.val+n, by omega⟩, 1) := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    have hi : i.val < k := by omega
    rw [List.replicate_succ, run, Weighted.comp]
    simp only [chain, step, dite_eq_left hi]
    have he := ih ⟨i.val+1, by omega⟩ (by simp; omega)
    simp only [chain] at he
    rw [he]
    simp [add_assoc, add_comm 1]

theorem run_past (i : Fin (k+1)) (n : ℕ) (hn : k < i.val+n) :
    (run (step G H) (List.replicate n false) (chain i)).2 = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ, run, Weighted.comp]
    by_cases hi : i.val < k
    · have he := ih ⟨i.val+1, by omega⟩ (by simp; omega)
      simp only [chain] at he
      simp [chain, step, hi, he]
    · simp [step, hi]

theorem shift_nilpotent (hk : 0 < k) : pair G H false ^ (k+1) = 0 := by
  have he : ∀ q, (run (step G H) (List.replicate (k+1) false) q).2 = 0 := by
    rintro (q | (_ | _))
    · exact run_past G H q _ (by omega)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp [List.replicate_succ, run, Weighted.comp, step, hub]
    · simp [List.replicate_succ, run, Weighted.comp, step, hub]
  have hw := word_matrix (step G H) (List.replicate (k+1) false)
  simp only [wordProd, List.map_replicate, List.reverse_replicate, List.prod_replicate] at hw
  rw [pair, hw]
  ext ⟨p,i⟩ ⟨q,j⟩
  simp [matrix, he]

def code (e : Fin k) : List Bool := [true] ++ List.replicate (e.val+1) false ++ [true] ++ [false]

theorem run_code (e : Fin k) : run (step G H) (code e) hub = (hub, family G H e) := by
  have h := run_chain G H 0 (e.val+1) (by simp)
  simp only [code, run_append, run_singleton]
  simp only [hub, step, h, chain, tail, Fin.val_zero, zero_add, Nat.succ_pos, ↓reduceDIte,
    Nat.add_sub_cancel, Matrix.one_mul, family]

theorem run_codes (v : List (Fin k)) :
    run (step G H) (v.flatMap code) hub = (hub, wordProd (family G H) v) := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    rw [List.flatMap_cons, run_append, run_code]
    simp [ih, wordProd]

theorem codes_length (v : List (Fin k)) : v.length ≤ (v.flatMap code).length := by
  induction v with
  | nil => simp
  | cons e v ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have hn : 0 < (code e).length := by simp [code]
    omega

end StrictStability.PairCode
