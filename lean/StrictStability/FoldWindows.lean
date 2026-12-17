module

public import StrictStability.Recurrence

@[expose] public section

/-! Eight-sign windows and the hierarchy of alternating residue classes. -/

namespace StrictStability.Fold

abbrev Signs := ℤ → Bool

def hit (x : Signs) (i : ℤ) : Prop := x i = x (i+2)

/-- Among the six equality indicators, all ones have the same parity. That parity
contains both a one and a zero. -/
def Good (x : Signs) (a : ℤ) : Prop :=
  ∃ i j, a ≤ i ∧ i < a+6 ∧ a ≤ j ∧ j < a+6 ∧ hit x i ∧ ¬hit x j ∧ i%2 = j%2 ∧
    ∀ k, a ≤ k → k < a+6 → hit x k → i%2 = k%2

def Repeats (x : Signs) : Prop :=
  ∀ (i : ℤ) (n : ℕ) (j : ℤ), ∃ k ≥ j, block x k n = block x i n

def retained (x : Signs) (r : ℤ) : Signs := fun i => x (r+2*i)

def Alternates (x : Signs) (r : ℤ) : Prop := ∀ i : ℤ, ¬hit x (r+2*i+1)

theorem hit_parity {x : Signs} (hg : ∀ a, Good x a) {i j : ℤ} (hi : hit x i) (hj : hit x j) :
    i%2 = j%2 := by
  suffices aux : ∀ n : ℕ, ∀ a b : ℤ, a ≤ b → b-a ≤ n → hit x a → hit x b → a%2 = b%2 by
    rcases le_total i j with h | h
    · exact aux (j-i).toNat i j h (by omega) hi hj
    · exact (aux (i-j).toNat j i h (by omega) hj hi).symm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab hdist ha hb
    have near (k : ℤ) (hl : a ≤ k) (hr : k < a+6) (hk : hit x k) : a%2 = k%2 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hp⟩ := hg a
      exact (hp a le_rfl (by omega) ha).symm.trans (hp k hl hr hk)
    by_cases hd : b < a+6
    · exact near b hab hd hb
    obtain ⟨k, _, hl, hr, _, _, hk, _⟩ := hg (a+1)
    have he : a%2 = k%2 := by
      by_cases h : k < a+6
      · exact near k (by omega) h hk
      · omega
    exact he.trans (ih (n-1) (by omega) k b (by omega) (by omega) hk hb)

theorem alternating_half {x : Signs} (hg : ∀ a, Good x a) :
    ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ Alternates x r := by
  obtain ⟨i, _, _, _, _, _, hi, _⟩ := hg 0
  refine ⟨i%2, by omega, fun k hk => ?_⟩
  have h := hit_parity hg hi hk
  omega

theorem good_period_even {x : Signs} (hg : ∀ a, Good x a) {p : ℤ}
    (hp : ∀ i, x (i+p) = x i) : p%2 = 0 := by
  obtain ⟨i, _, _, _, _, _, hi, _⟩ := hg 0
  have hj : hit x (i+p) := by
    rw [hit, show i+p+2 = i+2+p by omega, hp, hp]
    exact hi
  have h := hit_parity hg hi hj
  omega

theorem block_eq_iff {x y : Signs} {i j : ℤ} {n : ℕ} :
    block x i n = block y j n ↔ ∀ k : ℕ, k < n → x (i+k) = y (j+k) := by
  rw [block, block, List.ofFn_inj]
  exact ⟨fun h k hk => congrFun h ⟨k, hk⟩, fun h => funext fun k => h _ k.isLt⟩

/-- A recurrence of an extension containing an equality indicator must be an even shift. -/
theorem retained_repeats {x : Signs} (hg : ∀ a, Good x a) (hr : Repeats x) (r : ℤ) :
    Repeats (retained x r) := by
  intro i n j
  let a := r+2*i
  obtain ⟨b, _, hl, hu, _, _, hb, _⟩ := hg a
  obtain ⟨k, hk, he⟩ := hr a (2*n+8) (r+2*j)
  have h := block_eq_iff.mp he
  have hbk : hit x (k+(b-a)) := by
    have h₁ := h (b-a).toNat (by omega)
    have h₂ := h (b-a+2).toNat (by omega)
    rw [show a+((b-a).toNat : ℤ) = b by omega, show ((b-a).toNat : ℤ) = b-a by omega] at h₁
    rw [show a+((b-a+2).toNat : ℤ) = b+2 by omega,
      show k+((b-a+2).toNat : ℤ) = k+(b-a)+2 by omega] at h₂
    exact h₁.trans (hb.trans h₂.symm)
  have hpar := hit_parity hg hb hbk
  refine ⟨(k-r)/2, by omega, block_eq_iff.mpr ?_⟩
  intro l hl'
  have hx := h (2*l) (by omega)
  unfold retained
  unfold a at *
  rw [show r+2*((k-r)/2+l) = k+((2*l : ℕ) : ℤ) by omega,
    show r+2*(i+l) = r+2*i+((2*l : ℕ) : ℤ) by omega]
  exact hx

/-- The unassigned class at depth `j` is `c j` modulo `2^j`. On its other child,
successive terms have opposite signs. The center may survive at all depths. -/
def Paperfolding (x : Signs) : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 0 ∧ ∀ j : ℕ,
    (c (j+1) = c j ∨ c (j+1) = c j + 2^j) ∧
    ∀ k : ℤ, x (c (j+1) + 2^j*(2*k+1)) ≠ x (c (j+1) + 2^j*(2*k+3))

/-- Iterating alternating halves produces compatible residues for the two-adic center. -/
theorem paperfolding_of_descent (P : Signs → Prop)
    (h : ∀ x, P x → ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ Alternates x r ∧ P (retained x r))
    {x : Signs} (hx : P x) : Paperfolding x := by
  classical
  choose r hr halt hp using fun y : {z : Signs // P z} => h y.1 y.2
  let y : ℕ → {z : Signs // P z} := Nat.rec ⟨x, hx⟩ fun _ v => ⟨retained v.1 (r v), hp v⟩
  let c : ℕ → ℤ := Nat.rec 0 fun j a => a + 2^j * r (y j)
  have hc (j : ℕ) : c (j+1) = c j + 2^j * r (y j) := rfl
  have hy (j : ℕ) (k : ℤ) : (y j).1 k = x (c j + 2^j*k) := by
    induction j generalizing k with
    | zero => change x k = x (0 + 2^0*k); simp
    | succ j ih =>
      change (y j).1 (r (y j) + 2*k) = _
      rw [ih, hc, pow_succ]
      congr 1
      ring
  refine ⟨c, rfl, fun j => ⟨?_, ?_⟩⟩
  · rcases hr (y j) with h0 | h1
    · left; rw [hc, h0, mul_zero, add_zero]
    · right; rw [hc, h1, mul_one]
  · intro k
    have ha := halt (y j) k
    rw [hit, hy, hy,
      show c j + 2^j*(r (y j) + 2*k + 1) = c (j+1) + 2^j*(2*k+1) by rw [hc]; ring,
      show c j + 2^j*(r (y j) + 2*k + 1 + 2) = c (j+1) + 2^j*(2*k+3) by rw [hc]; ring] at ha
    exact ha

end StrictStability.Fold
