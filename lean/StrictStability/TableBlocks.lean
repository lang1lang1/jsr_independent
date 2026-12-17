module

public import StrictStability.Table

@[expose] public section

/-! Blocking a binary table preserves all three neighbor relations. -/

namespace StrictStability.Table.Blocks

variable {B D : Type} {m : ℕ}

def group (m : ℕ) (z : ℕ → B) (n : ℕ) (i : Fin m) : B := z (m*n+i)

def spread (hm : 0 < m) (z : ℕ → Fin m → B) (n : ℕ) : B := z (n/m) ⟨n%m,Nat.mod_lt _ hm⟩

theorem spread_at (hm : 0 < m) (z : ℕ → Fin m → B) (n : ℕ) (i : Fin m) :
    spread hm z (m*n+i) = z n i := by
  simp [spread, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

variable (T : Table B Bool) (hm : 0 < m) (dec : (Fin m → Bool) → D)

def cross (a b : Fin m → B) (d : ℕ) := ∀ i j : Fin m,
  (2*i.val = d+j.val → T.left (a i) (b j)) ∧ (2*i.val+1 = d+j.val → T.right (a i) (b j))

def combine : Table (Fin m → B) D where
  root a := T.root (a ⟨0,hm⟩)
  next a b := ∀ i j : Fin m, (i.val+1=j.val → T.next (a i) (a j)) ∧
    (i.val+1=m+j.val → T.next (a i) (b j))
  left a b := cross T a b 0
  right a b := cross T a b m
  output a := dec (fun i => T.output (a i))

theorem group_solution {z : ℕ → B} (hz : T.Solution z) :
    (combine T hm dec).Solution (group m z) := by
  refine ⟨by simpa [combine,group] using hz.1,fun n => ⟨?_,?_,?_⟩⟩
  · intro i j
    constructor <;> intro h <;> unfold group
    · rw [show m*n+j.val = m*n+i.val+1 by omega]; exact (hz.2 _).1
    · rw [show m*(n+1)+j.val = m*n+i.val+1 by rw [Nat.mul_succ]; omega]; exact (hz.2 _).1
  · intro i j
    constructor <;> intro h <;> unfold group
    · rw [show m*(2*n)+j.val = 2*(m*n+i.val) by rw [mul_left_comm]; omega]; exact (hz.2 _).2.1
    · rw [show m*(2*n)+j.val = 2*(m*n+i.val)+1 by rw [mul_left_comm]; omega]; exact (hz.2 _).2.2
  · intro i j
    constructor <;> intro h <;> unfold group
    · rw [show m*(2*n+1)+j.val = 2*(m*n+i.val) by rw [Nat.mul_succ,mul_left_comm]; omega]; exact (hz.2 _).2.1
    · rw [show m*(2*n+1)+j.val = 2*(m*n+i.val)+1 by rw [Nat.mul_succ,mul_left_comm]; omega]; exact (hz.2 _).2.2

theorem spread_solution {z : ℕ → Fin m → B} (hz : (combine T hm dec).Solution z) :
    T.Solution (spread hm z) := by
  refine ⟨by simpa [spread,combine] using hz.1,fun n => ?_⟩
  obtain ⟨k,i,rfl⟩ : ∃ k, ∃ i : Fin m, n = m*k+i.val :=
    ⟨n/m,⟨n%m,Nat.mod_lt _ hm⟩,(Nat.div_add_mod n m).symm⟩
  obtain ⟨hn,hl,hr⟩ := hz.2 k
  unfold Tests
  rw [spread_at]
  refine ⟨?_,?_,?_⟩
  · by_cases hi : i.val+1 < m
    · rw [add_assoc,spread_at hm z k ⟨i.val+1,hi⟩]
      exact (hn _ _).1 rfl
    · rw [show m*k+i.val+1 = m*(k+1)+0 by rw [Nat.mul_succ]; omega,spread_at hm z (k+1) ⟨0,hm⟩]
      exact (hn _ _).2 (by simp; omega)
  · by_cases hi : 2*i.val < m
    · rw [show 2*(m*k+i.val) = m*(2*k)+2*i.val by rw [mul_left_comm m 2]; omega,spread_at hm z (2*k) ⟨2*i.val,hi⟩]
      exact (hl _ _).1 (by simp)
    · let j : Fin m := ⟨2*i.val-m,by omega⟩
      rw [show 2*(m*k+i.val) = m*(2*k+1)+j.val by rw [Nat.mul_succ,mul_left_comm m 2]; unfold j; simp; omega,spread_at]
      exact (hr _ _).1 (by unfold j; simp; omega)
  · by_cases hi : 2*i.val+1 < m
    · rw [show 2*(m*k+i.val)+1 = m*(2*k)+(2*i.val+1) by rw [mul_left_comm m 2]; omega,spread_at hm z (2*k) ⟨2*i.val+1,hi⟩]
      exact (hl _ _).2 (by simp)
    · let j : Fin m := ⟨2*i.val+1-m,by omega⟩
      rw [show 2*(m*k+i.val)+1 = m*(2*k+1)+j.val by rw [Nat.mul_succ,mul_left_comm m 2]; unfold j; simp; omega,spread_at]
      exact (hr _ _).2 (by unfold j; simp; omega)

end StrictStability.Table.Blocks
