module

public import StrictStability.FoldWindows

@[expose] public section

/-! Residue classes, recurrence and nonperiodicity of paperfoldings. -/

namespace StrictStability.Fold

variable {x : Signs} {r : ℤ}

theorem Paperfolding.peel (hp : Paperfolding x) :
    ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ Alternates x r ∧ Paperfolding (retained x r) := by
  obtain ⟨c, h0, hc⟩ := hp
  let d : ℕ → ℤ := fun j => (c (j+1)-c 1)/2
  have hd (j : ℕ) : c (j+1) = c 1 + 2*d j := by
    induction j with
    | zero => simp [d]
    | succ j ih =>
      rcases (hc (j+1)).1 with h | h
      · unfold d at *; omega
      · rw [pow_succ] at h
        unfold d at *
        omega
  refine ⟨c 1, by simpa [h0] using (hc 0).1, ?_, d, by simp [d], fun j => ⟨?_, ?_⟩⟩
  · intro k
    have h := (hc 0).2 k
    rw [pow_zero, one_mul, one_mul, ← add_assoc, ← add_assoc (c 1) (2*k) 3] at h
    unfold hit
    rwa [show c 1 + 2*k + 1 + 2 = c 1 + 2*k + 3 by omega]
  · have hj := hd j
    have hk := hd (j+1)
    rcases (hc (j+1)).1 with h | h
    · left; omega
    · right; rw [pow_succ] at h; omega
  · intro k
    have h := (hc (j+1)).2 k
    rw [hd (j+1), pow_succ] at h
    unfold retained
    convert h using 2 <;> ring

theorem Alternates.near (h : Alternates x r) (i : ℤ) : ¬(hit x i ∧ hit x (i+1)) := by
  rintro ⟨h₁, h₂⟩
  by_cases he : (i-r)%2 = 0
  · exact h ((i-r)/2) (by rwa [show r+2*((i-r)/2)+1 = i+1 by omega])
  · exact h ((i-r)/2) (by rwa [show r+2*((i-r)/2)+1 = i by omega])

private theorem bool_triple : ∀ a b c d : Bool, ¬(a = c ∧ b = d) →
    (a = b ∨ b = c ∨ c = d) ∧ (a ≠ b ∨ b ≠ c ∨ c ≠ d) := by decide

theorem Paperfolding.good (hp : Paperfolding x) (a : ℤ) : Good x a := by
  obtain ⟨r, _, hr, hret⟩ := hp.peel
  obtain ⟨s, _, hs, _⟩ := hret.peel
  let i := (a-r+1)/2
  let b := r+2*i
  have hb : b = a ∨ b = a+1 := by unfold b i; omega
  have hd := hs.near i
  have ht := bool_triple (retained x r i) (retained x r (i+1)) (retained x r (i+2))
    (retained x r (i+3)) (by simpa only [hit, show i+1+2 = i+3 by omega] using hd)
  have he : (hit x b ∨ hit x (b+2) ∨ hit x (b+4)) ∧
      (¬hit x b ∨ ¬hit x (b+2) ∨ ¬hit x (b+4)) := by
    unfold hit
    rw [show b+2+2 = b+4 by omega, show b+4+2 = b+6 by omega]
    unfold retained at ht
    rwa [show r+2*i = b from rfl, show r+2*(i+1) = b+2 by unfold b; omega,
      show r+2*(i+2) = b+4 by unfold b; omega, show r+2*(i+3) = b+6 by unfold b; omega] at ht
  have h₁ : ∃ u, a ≤ u ∧ u < a+6 ∧ hit x u ∧ u%2 = r%2 := by
    have hbr : b%2 = r%2 := by unfold b; omega
    rcases he.1 with h | h | h
    · exact ⟨b, by omega, by omega, h, by omega⟩
    · exact ⟨b+2, by omega, by omega, h, by omega⟩
    · exact ⟨b+4, by omega, by omega, h, by omega⟩
  have h₂ : ∃ u, a ≤ u ∧ u < a+6 ∧ ¬hit x u ∧ u%2 = r%2 := by
    have hbr : b%2 = r%2 := by unfold b; omega
    rcases he.2 with h | h | h
    · exact ⟨b, by omega, by omega, h, by omega⟩
    · exact ⟨b+2, by omega, by omega, h, by omega⟩
    · exact ⟨b+4, by omega, by omega, h, by omega⟩
  obtain ⟨u, hu, hu', hu'', hu₀⟩ := h₁
  obtain ⟨v, hv, hv', hv'', hv₀⟩ := h₂
  refine ⟨u, v, hu, hu', hv, hv', hu'', hv'', by omega, fun k _ _ hk => ?_⟩
  by_contra h
  exact hr ((k-r)/2) (by rwa [show r+2*((k-r)/2)+1 = k by omega])

theorem Paperfolding.aperiodic (hp : Paperfolding x) (n : ℕ) (hn : 0 < n) :
    ¬∀ i : ℤ, x (i+n) = x i := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    intro hper
    have he := good_period_even hp.good hper
    obtain ⟨r, _, _, hr⟩ := hp.peel
    apply ih (n/2) (by omega) hr (by omega)
    intro i
    unfold retained
    rw [show r+2*(i+↑(n/2)) = r+2*i+n by omega, hper]

theorem Alternates.shift (h : Alternates x r) (i t : ℤ) :
    x (r+2*i+1+4*t) = x (r+2*i+1) := by
  have step (k : ℤ) : x (r+2*k+1+4) = x (r+2*k+1) := by
    have h₁ := h k
    have h₂ := h (k+1)
    unfold hit at *
    rw [show r+2*(k+1)+1 = r+2*k+1+2 by omega,
      show r+2*k+1+2+2 = r+2*k+1+4 by omega] at h₂
    exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → c = a by decide) _ _ _ h₁ h₂
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show r+2*i+1+4*((n:ℤ)+1) = r+2*(i+2*n)+1+4 by omega, step,
      show r+2*(i+2*n)+1 = r+2*i+1+4*n by omega, ih]
  | pred n ih =>
    rw [← ih, show r+2*i+1+4*(-(n:ℤ)) = r+2*(i-2*n-2)+1+4 by omega, step]
    congr 1
    omega



private theorem progression_one (hp : Paperfolding x) (a : ℤ) :
    ∃ b m : ℤ, 0 < m ∧ ∀ t : ℤ, x (a+2*(b+t*m)) = x a := by
  obtain ⟨r, _, hr, hr'⟩ := hp.peel
  by_cases h : (a-r)%2 = 0
  · obtain ⟨s, _, hs, _⟩ := hr'.peel
    have he : ∃ k, retained x r (s+2*k+1) = x a := by
      have ha := hs 0
      unfold hit at ha
      by_cases h₁ : retained x r (s+2*0+1) = x a
      · exact ⟨0, h₁⟩
      · refine ⟨1, ?_⟩
        have hh := (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ ha h₁
        rwa [show s+2*1+1 = s+2*0+1+2 by omega]
    obtain ⟨k, hk⟩ := he
    refine ⟨s+2*k+1-(a-r)/2, 4, by decide, fun t => ?_⟩
    have ht := (hs.shift k t).trans hk
    unfold retained at ht
    convert ht using 2
    omega
  · refine ⟨0, 2, by decide, fun t => ?_⟩
    convert hr.shift ((a-r)/2) t using 2 <;> omega

/-- Every factor has a full arithmetic progression of occurrences, including factors
that contain the unique site left unassigned by all finite levels. -/
theorem Paperfolding.progression (hp : Paperfolding x) (a : ℤ) (n : ℕ) :
    ∃ b m : ℤ, 0 < m ∧ ∀ t : ℤ, block x (a+2*(b+t*m)) n = block x a n := by
  induction n using Nat.strong_induction_on generalizing x a with
  | h n ih =>
    by_cases hn : n ≤ 1
    · obtain ⟨b, m, hm, ht⟩ := progression_one hp a
      refine ⟨b, m, hm, fun t => block_eq_iff.mpr fun k hk => ?_⟩
      rw [show k = 0 by omega, Nat.cast_zero, add_zero, add_zero, ht]
    obtain ⟨r, _, hr, hr'⟩ := hp.peel
    let a' := (a-r+1)/2
    obtain ⟨b, m, hm, ht⟩ := ih ((n+1)/2) (by omega) hr' a'
    refine ⟨2*b, 2*m, by omega, fun t => block_eq_iff.mpr fun k hk => ?_⟩
    rw [show a+2*(2*b+t*(2*m))+k = a+k+4*(b+t*m) by ring]
    by_cases he : (a+k-r)%2 = 0
    · let l := ((a+k-r)/2-a').toNat
      have hl : l < (n+1)/2 := by unfold l a'; omega
      have hx := block_eq_iff.mp (ht t) l hl
      unfold retained at hx
      unfold l a' at hx
      convert hx using 2 <;> omega
    · convert hr.shift ((a+k-r)/2) (b+t*m) using 2 <;> omega

theorem Paperfolding.uniformlyRecurrent (hp : Paperfolding x) : UniformlyRecurrent x := by
  intro i n
  obtain ⟨b, m, hm, ht⟩ := hp.progression i n
  refine ⟨(2*m).toNat, fun j => ?_⟩
  let u := i+2*b-j
  let t := -(u/(2*m))
  have h : i+2*(b+t*m) = j + u%(2*m) := by
    rw [Int.emod_def]
    unfold t
    have hu : i+2*b = j+u := by unfold u; omega
    linear_combination hu
  have hlo := Int.emod_nonneg u (by omega : 2*m ≠ 0)
  have hhi := Int.emod_lt_of_pos u (by omega : 0 < 2*m)
  exact ⟨_, by rw [h]; omega, by rw [h]; omega, ht t⟩

end StrictStability.Fold
