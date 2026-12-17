module

public import StrictStability.UniversalLanguage
public import StrictStability.EffectiveEntries
public import StrictStability.ReaderMarks

@[expose] public section

/-! A critical selector clock pins down the program track of the universal reader. -/

namespace StrictStability.Universal

private theorem projected {a : ℕ → Bool} {c : ℕ → ℤ} {x : ℤ → Bool} {S : ℕ → Prop}
    (ha : Table.Threshold S a) (hc : Reader.Compatible c)
    (ho : ∀ i j, Reader.layerAt c i = some j → x i = a j) : Clock.ReaderMarks S x := by
  obtain ⟨K,hK⟩ := Reader.regular_tail c
  rcases ha with h | ⟨n,hn,hs,h⟩
  · refine Or.inl ⟨K, fun i hi => ?_⟩
    obtain ⟨j,hj⟩ := hK i hi
    exact (ho i j hj).trans (h j)
  · refine Or.inr ⟨n,c n,K,hn,hs, fun i hi => ?_⟩
    obtain ⟨j,hj⟩ := hK i hi
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ho i j hj] using (h j).trans (hc.layer_iff hj n)

theorem sound {a : ℕ → Bool × Bool} {c : ℕ → ℤ} {x y : ℤ → Bool} {e : ℕ}
    (ha : Language a) (hc : Reader.Compatible c)
    (ho : ∀ i j, Reader.layerAt c i = some j → (x i,y i) = a j) (hr : UniformlyRecurrent x)
    (he : Extremal (fun bit => Clock.edge bit (select e)) x) : Clock.ReaderMarks (Accept e) y := by
  have hx : Table.Threshold (fun k => ∀ j, (a j).1 = true ↔ k ≤ j) (Prod.fst ∘ a) := by
    rcases ha.1 with h | ⟨k,hk,_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,hk,h,h⟩
  have hm : Clock.ReaderMarks (fun k => ∀ j, (a j).1 = true ↔ k ≤ j) x :=
    projected hx hc (fun i j h => congrArg Prod.fst (ho i j h))
  obtain ⟨k,_,hk,ht⟩ := Clock.threshold_of_extremal (select_range e).1 (select_range e).2 hr hm he
  rw [select_eq] at ht
  have heq : e+1 = k := (pow_right_strictMono₀ (by decide : 1 < (4 : ℕ))).injective
    ((pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1/2) (by norm_num)).injective ht)
  subst k
  apply projected (a := Prod.snd ∘ a) _ hc (fun i j h => congrArg Prod.snd (ho i j h))
  rcases ha.2.1 with h | ⟨n,hn,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨n,hn,ha.2.2 e n hk hn h,h⟩

private theorem unique {n m : ℕ} (h : ∀ j, decide (n ≤ j) = true ↔ m ≤ j) : n = m := by
  simp only [decide_eq_true_eq] at h
  exact le_antisymm ((h m).mpr le_rfl) ((h n).mp le_rfl)

theorem blank (e : ℕ) : ∃ a, Language a ∧ (∀ j, (a j).1 = true ↔ e+1 ≤ j) ∧
    (∀ j, (a j).2 = false) := by
  refine ⟨fun j => (decide (e+1 ≤ j),false), ⟨Or.inr ⟨e+1,Nat.succ_pos _,trivial,?_⟩,
    Or.inl (fun _ => rfl), ?_⟩, ?_, fun _ => rfl⟩
  · simp
  · intro f n _ _ h
    exact False.elim (Bool.false_ne_true ((h n).mpr le_rfl))
  · simp

theorem realize {e n : ℕ} (hn : 0 < n) (h : Accept e n) : ∃ a, Language a ∧
    (∀ j, (a j).1 = true ↔ e+1 ≤ j) ∧ (∀ j, (a j).2 = true ↔ n ≤ j) := by
  refine ⟨fun j => (decide (e+1 ≤ j),decide (n ≤ j)), ⟨Or.inr ⟨e+1,Nat.succ_pos _,trivial,?_⟩,
    Or.inr ⟨n,hn,trivial,?_⟩, ?_⟩, ?_, ?_⟩
  · simp
  · simp
  · intro f m hf _ hm
    rwa [← Nat.succ.inj (unique hf), ← unique hm]
  · simp
  · simp

end StrictStability.Universal
