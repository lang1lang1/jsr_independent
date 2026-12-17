module

public import StrictStability.PairCode

@[expose] public section

/-! Complete returns and the two ends of an arbitrary binary path. -/

open StrictStability.Weighted
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace StrictStability.PairCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
variable (G : M ι) (H : Fin k → M ι)

private def LastPart (H : Fin k → M ι) (R : M ι) : Prop := R = 1 ∨ ∃ i, R = H i

private def Finished (n : ℕ) (W : M ι) : Prop :=
  ∃ (v : List (Fin k)) (R : M ι), LastPart H R ∧ W = wordProd (family G H) v * R ∧
    n ≤ (k+3) * (v.length + 1)

private def Located (n : ℕ) (q : State k) (W : M ι) : Prop :=
  W = 0 ∨ match q with
  | .inr false => Finished G H n W
  | .inr true => Finished G H (n-1) W
  | .inl i => (W = 1 ∧ n ≤ i.val) ∨
      ∃ V, Finished G H (n - (i.val+2)) V ∧ W = G * V

private theorem finished_start {n : ℕ} (hn : n ≤ k + 3) {W : M ι} (hw : LastPart H W) :
    Finished G H n W := ⟨[], W, hw, by simp, by simpa using hn⟩

private theorem finished_next {n : ℕ} {V : M ι} (h : Finished G H n V) (e : Fin k)
    (m : ℕ) (hm : m ≤ n + (k+3)) : Finished G H m (H e * (G * V)) := by
  obtain ⟨v, R, hr, rfl, hn⟩ := h
  refine ⟨v ++ [e], R, hr, ?_, ?_⟩
  · rw [wordProd_append, show wordProd (family G H) [e] = H e * G by simp [wordProd, family]]
    simp only [mul_assoc]
  · rw [List.length_append, List.length_singleton, Nat.mul_add _ _ 1, Nat.mul_one]
    omega

private theorem located_step {n : ℕ} {q : State k} {W : M ι} (h : Located G H n q W) (b : Bool) :
    Located G H (n+1) (step G H b q).1 ((step G H b q).2 * W) := by
  rcases h with rfl | h
  · exact .inl (mul_zero _)
  rcases q with i | (_ | _)
  · cases b with
    | false =>
      by_cases hi : i.val < k
      · simp only [step, dite_eq_left hi, one_mul]
        right
        rcases h with ⟨he, hn⟩ | ⟨V, hv, he⟩
        · exact .inl ⟨he, by simp; omega⟩
        · exact .inr ⟨V, by simpa only [show n+1-(i.val+1+2) = n-(i.val+2) by omega] using hv, he⟩
      · simp only [step, hi, ↓reduceDIte, zero_mul]
        exact .inl rfl
    | true =>
      by_cases hi : 0 < i.val
      · simp only [step, dite_eq_left hi]
        right
        rcases h with ⟨rfl, hn⟩ | ⟨V, hv, he⟩
        · rw [mul_one]
          exact finished_start G H (by omega) (.inr ⟨_, rfl⟩)
        · rw [he]
          exact finished_next G H hv _ _ (by omega)
      · simp only [step, hi, ↓reduceDIte, zero_mul]
        exact .inl rfl
  · cases b with
    | false => simpa only [step, one_mul, Located, hub, Nat.add_sub_cancel] using
        (Or.inr h : W = 0 ∨ Finished G H n W)
    | true => exact .inl (zero_mul _)
  · cases b with
    | false => exact .inl (zero_mul _)
    | true =>
      right
      exact .inr ⟨W, by simpa [show n+1-2 = n-1 by omega] using h, rfl⟩

private theorem located_run (w : List Bool) (p : State k) :
    Located G H w.length (run (step G H) w p).1 (run (step G H) w p).2 := by
  induction w using List.reverseRecOn with
  | nil =>
    right
    rcases p with i | (_ | _)
    · exact .inl ⟨rfl, Nat.zero_le _⟩
    · exact finished_start G H (Nat.zero_le _) (.inl rfl)
    · exact finished_start G H (Nat.zero_le _) (.inl rfl)
  | append_singleton w b ih =>
    rw [run_append, run_singleton, List.length_append, List.length_singleton]
    exact located_step G H ih b

/-- Each nonzero block is a product of returns with at most one incomplete step at each end. -/
theorem decompose (w : List Bool) (p : State k) :
    (run (step G H) w p).2 = 0 ∨
    ∃ (v : List (Fin k)) (L R : M ι), (L = 1 ∨ L = G) ∧ (R = 1 ∨ ∃ i, R = H i) ∧
      (run (step G H) w p).2 = L * wordProd (family G H) v * R ∧
      w.length ≤ (k+3) * (v.length + 2) := by
  have h := located_run G H w p
  generalize (run (step G H) w p).1 = q at h
  rcases h with h | h
  · exact .inl h
  right
  rcases q with i | (_ | _)
  · rcases h with ⟨h, hn⟩ | ⟨V, ⟨v, R, hr, hV, hn⟩, hw⟩
    · exact ⟨[], 1, 1, .inl rfl, .inl rfl, by simp [h], by simp; omega⟩
    · refine ⟨v, G, R, .inr rfl, hr, by rw [hw, hV, mul_assoc], ?_⟩
      rw [show v.length + 2 = v.length + 1 + 1 by omega, Nat.mul_add _ _ 1, Nat.mul_one]
      omega
  · obtain ⟨v, R, hr, hv, hn⟩ := h
    exact ⟨v, 1, R, .inl rfl, hr, by rwa [one_mul], hn.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · obtain ⟨v, R, hr, hv, hn⟩ := h
    refine ⟨v, 1, R, .inl rfl, hr, by rwa [one_mul], ?_⟩
    rw [show v.length + 2 = v.length + 1 + 1 by omega, Nat.mul_add _ _ 1, Nat.mul_one]
    omega

end StrictStability.PairCode
