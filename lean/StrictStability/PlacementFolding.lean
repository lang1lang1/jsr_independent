module

public import StrictStability.ReaderOpposite

@[expose] public section

/-! A folding sequence with prescribed center and directions at every layer. -/

namespace StrictStability.Reader.Placement
open Fold
noncomputable section

variable {a : Center} {j k : ℕ} {n t u : ℤ}

def canon (a : Center) : Center := fun j => a j % 2^j

theorem canon_same (a : Center) : SameCenter (canon a) a := by
  intro j; exact Int.dvd_self_sub_emod

theorem canon_digit (h : Coherent a) (j : ℕ) :
    canon a (j+1) = canon a j ∨ canon a (j+1) = canon a j + 2^j := by
  have he : (2:ℤ)^j ∣ canon a (j+1) - canon a j := by
    have hd := (pow_dvd_pow (2:ℤ) (Nat.le_succ j)).trans ((canon_same a).symm (j+1))
    have ht := dvd_add (dvd_add hd (h (Nat.le_succ j))) (canon_same a j)
    convert ht using 1; ring
  have hp : 0 < (2:ℤ)^j := by positivity
  have lo (k : ℕ) : 0 ≤ canon a k := Int.emod_nonneg _ (by positivity)
  have hi (k : ℕ) : canon a k < 2^k := Int.emod_lt_of_pos _ (by positivity)
  have hu := hi (j+1)
  rw [pow_succ] at hu
  obtain ⟨z,hz⟩ := he
  have hz' : 0 ≤ z ∧ z < 2 := by
    constructor
    · by_contra! hneg
      have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hp.le
      linarith [lo (j+1),hi j]
    · by_contra! hpos
      have := mul_le_mul_of_nonneg_left hpos hp.le
      linarith [lo j]
  rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;> simp at hz <;> omega

theorem get_spot (ha : Coherent a) (hn : Near a n j) (he : ¬ Near a n (j+1)) : ∃ t, Spot a j t n := by
  obtain ⟨p,hp⟩ := hn.sub (ha (show j ≤ j+2 by omega) : Near a (a (j+2)) j)
  have hodd : ¬ 2 ∣ p := by
    intro hd
    apply he
    apply Near.move (u := a (j+2)) (ha (Nat.le_succ (j+1)))
    rw [hp,pow_succ]; exact mul_dvd_mul_left _ hd
  exact ⟨p/2,0,by rw [show 2*(p/2)+1 = p by omega]; linear_combination hp⟩

theorem spot_eq (ha : Coherent a) (h : Spot a j t n) (h' : Spot a k u n) :
    j = k ∧ t % 2 = u % 2 := by
  have he : j = k := by
    rcases lt_trichotomy j k with hlt|he|hgt
    · exact (h.away ha ((h'.near ha).down ha hlt)).elim
    · exact he
    · exact (h'.away ha ((h.near ha).down ha hgt)).elim
  subst k
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  rw [pow_succ,pow_succ] at hp hq
  have hm : (2:ℤ)^j*(2*t+1+4*p) = 2^j*(2*u+1+4*q) := by linear_combination hq-hp
  have := mul_left_cancel₀ (by positivity : (2:ℤ)^j ≠ 0) hm
  exact ⟨rfl,by omega⟩

def χ (t : ℤ) := decide (t % 2 = 0)

theorem flipχ (t : ℤ) : χ (t+1) = !χ t := by apply Bool.eq_iff_iff.mpr; simp [χ]; omega

def seq (a : Center) (w : ℕ → Bool) (n : ℤ) : Bool := by
  classical
  exact decide (∃ j t, Spot a j t n ∧ mulSign (w j) (χ t) = true)

theorem read (ha : Coherent a) (w : ℕ → Bool) (hs : Spot a j t n) :
    seq a w n = mulSign (w j) (χ t) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [seq,decide_eq_true_iff]
  constructor
  · rintro ⟨k,u,hu,he⟩
    obtain ⟨rfl,hp⟩ := spot_eq ha hs hu
    simpa only [χ,hp] using he
  · exact fun he => ⟨j,t,hs,he⟩

theorem around (ha : Coherent a) (w : ℕ → Bool) : Around (seq a w) (canon a) := by
  refine ⟨by simp [canon],canon_digit ha,fun j p => ?_⟩
  have he : (2:ℤ)^(j+1) ∣ canon a (j+1) - a (j+2) := by
    convert dvd_sub ((canon_same a).symm (j+1)) (ha (Nat.le_succ (j+1))) using 1; ring
  obtain ⟨z,hz⟩ := he
  have hs (p : ℤ) : Spot a j (z+p) (point (canon a) j p) := by
    refine ⟨0,?_⟩; rw [pow_succ] at hz; unfold point; linear_combination hz
  rw [read ha w (hs p),read ha w (hs (p+1)),← add_assoc,flipχ]
  exact (by decide : ∀ a b, mulSign a b ≠ mulSign a (!b)) _ _

theorem point_of_spot {x : Signs} {c : Center} (hx : Around x c) (he : SameCenter c a)
    (hs : Spot a j t n) : ∃ k, n = point c j k := by
  obtain ⟨p,hp⟩ := spot_point hx he j
  obtain ⟨q,hq⟩ := hs
  rw [pow_succ,pow_succ,hp] at hq
  exact ⟨p+t+2*q,by unfold point at hq ⊢; linear_combination hq⟩

end
end StrictStability.Reader.Placement

