module

public import StrictStability.FoldRuns

@[expose] public section

/-! Counting interior bad windows and splitting a word at an occurrence. -/

noncomputable section
namespace StrictStability.Fold.Loss
open scoped Classical

def faults (x : Signs) (a : ℤ) (n : ℕ) := (Finset.Ioc a (a+n-7)).filter fun i => ¬Good x i

def numFaults (x : Signs) (a : ℤ) (n : ℕ) : ℝ := (faults x a n).card

theorem mem_faults {x : Signs} {a j : ℤ} {n : ℕ} :
    j ∈ faults x a n ↔ a < j ∧ j + 7 ≤ a+n ∧ ¬Good x j := by
  simp only [faults, Finset.mem_filter, Finset.mem_Ioc]
  rw [le_sub_iff_add_le, and_assoc]

theorem faults_clean {x : Signs} {a : ℤ} {n : ℕ} (hg : Clean x a n) : numFaults x a n = 0 := by
  have he : faults x a n = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hl, hu, hn⟩ := mem_faults.mp hi
    exact hn (hg i hl hu)
  simp [numFaults, he]

theorem split_faults {x : Signs} {a : ℤ} {n : ℕ} (hg : ¬Clean x a n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      numFaults x a k + numFaults x (a+k) (n-k) + 1 ≤ numFaults x a n := by
  unfold Clean at hg
  push Not at hg
  obtain ⟨j, hl, hu, hj⟩ := hg
  let k := (j-a).toNat
  have he : a+k = j := by unfold k; omega
  let A := faults x a k
  let B := faults x (a+k) (n-k)
  have hsub : insert j (A ∪ B) ⊆ faults x a n := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_union] at hi
    rcases hi with rfl | hi | hi
    · exact mem_faults.mpr ⟨hl,hu,hj⟩
    · obtain ⟨hl', hu', h⟩ := mem_faults.mp hi
      exact mem_faults.mpr ⟨hl', by omega, h⟩
    · obtain ⟨hl', hu', h⟩ := mem_faults.mp hi
      exact mem_faults.mpr ⟨by omega, by omega, h⟩
  have hne : j ∉ A ∪ B := by
    rw [Finset.mem_union]
    rintro (h | h) <;> have := mem_faults.mp h <;> omega
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj'
    have := mem_faults.mp hi
    have := mem_faults.mp hj'
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hne, Finset.card_union_of_disjoint hd] at hcard
  refine ⟨k, by omega, by omega, ?_⟩
  unfold numFaults
  exact_mod_cast hcard

theorem shifted_defect (x : Signs) (a : ℤ) (i : ℕ) :
    defect (forward x a) i = defect (forward x (a+i)) 0 := by
  simp [defect, d, forward, add_assoc]

theorem sum_faults (x : Signs) (a : ℤ) (n : ℕ) :
    ((∑ i ∈ Finset.range (n-7), defect (forward x (a+1)) i : ℤ) : ℝ) = numFaults x a n := by
  let F := (Finset.range (n-7)).filter fun i : ℕ => ¬Good x (a+1+i)
  have he (i : ℕ) : defect (forward x (a+1)) i = if ¬Good x (a+1+i) then 1 else 0 := by
    rw [shifted_defect]
    have hg := good_iff x (a+1+i)
    have h : ∀ a b c d e f : Bool, bad a b c d e f = 0 ∨ bad a b c d e f = 1 := by decide +kernel
    have hd : defect (forward x (a+1+i)) 0 = 0 ∨ defect (forward x (a+1+i)) 0 = 1 := h _ _ _ _ _ _
    split
    · exact hd.resolve_left (mt hg.mp (by assumption))
    · exact hg.mpr (by tauto)
  have hcard : F.card = (faults x a n).card := by
    apply Finset.card_bij (fun (i : ℕ) _ => a+1+i)
    · intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
      have := Finset.mem_range.mp h₁
      exact mem_faults.mpr ⟨by omega, by omega, h₂⟩
    · intro i hi j hj heq; omega
    · intro j hj
      obtain ⟨hl,hu,hbad⟩ := mem_faults.mp hj
      refine ⟨(j-a-1).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [show a+1+↑(j-a-1).toNat = j by omega]
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, numFaults, ← hcard]
  simp [F]

end StrictStability.Fold.Loss
