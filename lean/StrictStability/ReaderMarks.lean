module

public import StrictStability.ReaderSynchronized
public import StrictStability.TableThreshold
public import StrictStability.ClockRealization

@[expose] public section

/-! Reading the threshold at a compatible sequence of residues modulo powers of four. -/

namespace StrictStability.Reader

/-- `c n` represents the residue of the singular position modulo `4^n`. -/
def Compatible (c : ℕ → ℤ) : Prop := ∀ n, (4:ℤ)^n ∣ c (n+1) - c n

def Regular (c : ℕ → ℤ) (i : ℤ) : Prop := ∃ j : ℕ, ¬ (4:ℤ)^(j+1) ∣ i - c (j+1)

open Classical in
noncomputable def layerAt (c : ℕ → ℤ) (i : ℤ) : Option ℕ :=
  if hi : Regular c i then some (Nat.find hi) else none

variable {c : ℕ → ℤ} {i : ℤ} {j : ℕ}

theorem Compatible.restrict (h : Compatible c) {k l : ℕ} (hk : k ≤ l)
    (hd : (4:ℤ)^l ∣ i - c l) : (4:ℤ)^k ∣ i - c k := by
  induction l, hk using Nat.le_induction with
  | base => exact hd
  | succ l _ ih =>
    apply ih
    rw [show i - c l = (i - c (l+1)) + (c (l+1) - c l) by omega]
    exact dvd_add (dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) hd) (h l)

theorem Compatible.layer_iff (h : Compatible c) (hj : layerAt c i = some j) (n : ℕ) :
    n ≤ j ↔ (4:ℤ)^n ∣ i - c n := by
  classical
  unfold layerAt at hj
  split at hj
  · rename_i hi
    obtain rfl := Option.some.inj hj
    constructor
    · cases n with
      | zero => simp
      | succ n => exact fun hn => not_not.mp (Nat.find_min hi (Nat.lt_of_succ_le hn))
    · intro hd
      by_contra! hn
      exact Nat.find_spec hi (h.restrict hn hd)
  · contradiction

private theorem all_pow_dvd {a : ℤ} (h : ∀ n : ℕ, (4:ℤ)^(n+1) ∣ a) : a = 0 := by
  by_contra hn
  have he := Int.natAbs_le_of_dvd_ne_zero (h a.natAbs) hn
  rw [Int.natAbs_pow] at he
  have hg := Nat.lt_pow_self (n := a.natAbs+1) (by decide : 1 < (4:ℕ))
  change 4^(a.natAbs+1) ≤ a.natAbs at he
  omega

theorem singular_unique {i k : ℤ} (hi : ¬ Regular c i) (hk : ¬ Regular c k) : i = k := by
  unfold Regular at hi hk
  push Not at hi hk
  apply sub_eq_zero.mp
  exact all_pow_dvd fun n => by simpa using dvd_sub (hi n) (hk n)

theorem regular_tail (c : ℕ → ℤ) : ∃ K : ℤ, ∀ i ≥ K, ∃ j, layerAt c i = some j := by
  suffices ∃ K : ℤ, ∀ i ≥ K, Regular c i by
    obtain ⟨K, hK⟩ := this
    exact ⟨K, fun i hi => by simp [layerAt, hK i hi]⟩
  by_cases h : ∃ k, ¬ Regular c k
  · obtain ⟨k, hk⟩ := h
    refine ⟨k+1, fun i hi => ?_⟩
    by_contra hn
    have := singular_unique hn hk
    omega
  exact ⟨0, fun i _ => by_contra fun hi => h ⟨i, hi⟩⟩

/-- The choice `θ = 1/3` gives `c n = (4^n - 1)/3`. -/
def third : ℕ → ℤ
  | 0 => 0
  | n+1 => third n + 4^n

theorem third_compatible : Compatible third := fun n => by simp [third]

theorem third_formula (n : ℕ) : 3 * third n + 1 = 4^n := by
  induction n with
  | zero => simp [third]
  | succ n ih => rw [third, pow_succ]; omega

theorem third_regular (i : ℤ) : ∃ j, layerAt third i = some j := by
  have hi : Regular third i := by
    by_contra hn
    unfold Regular at hn
    push Not at hn
    have h : 3*i + 1 = 0 := all_pow_dvd fun n => by
      rw [show 3*i + 1 = 3*(i - third (n+1)) + 4^(n+1) by have := third_formula (n+1); omega]
      exact dvd_add (dvd_mul_of_dvd_right (hn n) 3) (dvd_refl _)
    omega
  simp [layerAt, hi]

variable {d : ℕ} {B : Type} {T : Table B Bool} {read : (Fin d → Bool) → Option (Phase × B)}
    {path : ℤ → RawEdge d} {code : ℕ → Fin d → Bool} {S : ℕ → Prop}

theorem Synchronized.marks (hs : Synchronized path code (layerAt c)) (hc : Compatible c)
    (lab : ℤ → Phase × B) (legal : ∀ n, Allows T read (path n) (lab n))
    (threshold : ∀ a, T.Produces a → Table.Threshold S a) :
    Clock.ReaderMarks S (fun i => T.output (lab i).2) := by
  obtain ⟨z, hz, _, he⟩ := hs.decode lab legal
  obtain ⟨K, hk⟩ := regular_tail c
  rcases threshold (fun j => T.output (z j)) ⟨z, hz, fun _ => rfl⟩ with h | ⟨n, hn, hs', h⟩
  · refine Or.inl ⟨K, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := hk i hi
    exact (he _ _ hj).trans (h j)
  · refine Or.inr ⟨n, c n, K, hn, hs', fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := hk i hi
    simpa only [Nat.cast_pow, Nat.cast_ofNat, he _ _ hj] using (h j).trans (hc.layer_iff hj n)

end StrictStability.Reader

