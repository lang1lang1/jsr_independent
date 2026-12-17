module

public import StrictStability.TableFrames

@[expose] public section

namespace StrictStability.Table.Tape

variable {D C : Type} {M : Rule D C} {reject : List D → Prop} {a h : ℕ → D}

private def record (a : ℕ → D) (j : ℕ) : D :=
  if hj : j = 0 then a 0 else if j % 2 = 0 then record a (j/2) else a (j/2)
termination_by j

theorem exists_history (a : ℕ → D) : ∃ h, History a h := by
  refine ⟨record a, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · rw [hj]
    rw [record]; simp [hj]
  · intro j
    rw [record]; simp [show (2*j+1)/2 = j by omega]

private theorem partition (j : ℕ) (hj : j ≠ 0) : ∃ r i : ℕ, i < 2^r ∧ j = 2^r+i := by
  have hl := Nat.pow_log_le_self 2 hj
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  rw [pow_succ] at hu
  exact ⟨Nat.log 2 j,j-2^Nat.log 2 j,by omega,by omega⟩

/-- Tile all dyadic rows using the successive accepting tape configurations. -/
theorem fill (hh : History a h) (ha : Accepts M reject) (hp : ∀ n, ¬ reject (row h n)) :
    (table M).Produces a := by
  classical
  let init : Frame M 0 := ⟨[M.blank], Layout.single 1 (by decide), true, .load ha.blank⟩
  let f : (r : ℕ) → Frame M r := Nat.rec init fun _ u => (u.extend hh ha hp).choose
  have link (r : ℕ) : Linked a h (f r) (f (r+1)) := ((f r).extend hh ha hp).choose_spec
  let root : Site D C := ⟨a 0,h 0,true,false,false,false,false,false,M.blank,M.blank,M.blank⟩
  let z : ℕ → Site D C := fun j => if j = 0 then root else
    (f (Nat.log 2 j)).atSite a h (j - 2^(Nat.log 2 j))
  have hz (r i : ℕ) (hi : i < 2^r) : z (2^r+i) = (f r).atSite a h i := by
    have hw : 0 < 2^r := Nat.pow_pos (by decide)
    have he := Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right (2^r) i)
      (show 2^r+i < 2^(r+1) by rw [pow_succ]; omega)
    unfold z
    rw [ite_eq_right (by omega), he, Nat.add_sub_cancel_left]
  refine ⟨z,⟨rfl,fun j => ?_⟩,fun j => ?_⟩
  · by_cases hj : j = 0
    · subst j
      change Horizontal M root (z (2^0+0)) ∧ Left M root root ∧ Right M root (z (2^0+0))
      rw [hz 0 0 (by decide)]
      exact ⟨fun he => by contradiction, ⟨rfl,fun he => by contradiction⟩,
        hh.odd 0, rfl, fun _ => ⟨rfl,rfl,rfl⟩, fun he => by contradiction⟩
    obtain ⟨r,i,hi,rfl⟩ := partition j hj
    unfold Tests
    rw [hz r i hi, show 2*(2^r+i)+1 = 2^(r+1)+(2*i+1) by rw [pow_succ]; omega,
      show 2*(2^r+i) = 2^(r+1)+2*i by rw [pow_succ]; omega,
      hz (r+1) (2*i) (by rw [pow_succ]; omega), hz (r+1) (2*i+1) (by rw [pow_succ]; omega)]
    refine ⟨fun _ => ⟨display_local (f r).safe i hi, fun he => ?_⟩, link r i hi⟩
    have hne : i+1 ≠ 2^r := of_decide_eq_false he
    rw [Nat.add_assoc, hz r (i+1) (by omega)]
    exact display_across i (by omega)
  · by_cases hj : j = 0
    · subst j; rfl
    obtain ⟨r,i,hi,rfl⟩ := partition j hj
    rw [hz r i hi]; rfl

end StrictStability.Table.Tape

