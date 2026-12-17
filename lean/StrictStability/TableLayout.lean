module

public import StrictStability.TableRun

@[expose] public section

namespace StrictStability.Table.Tape

/-- A partition of a physical row into consecutive nonempty tape intervals. -/
structure Layout (w k : ℕ) where
  idx : ℕ → ℕ
  first : idx 0 = 0
  last : idx (w-1) + 1 = k
  bound : ∀ i < w, idx i < k
  adj : ∀ i, i+1 < w → idx (i+1) = idx i ∨ idx (i+1) = idx i + 1

namespace Layout

variable {w k : ℕ} (L : Layout w k)

def single (w : ℕ) (hw : 0 < w) : Layout w w where
  idx := id
  first := rfl
  last := Nat.sub_add_cancel hw
  bound _ hi := hi
  adj _ _ := Or.inr rfl

def start (i : ℕ) := decide (i = 0 ∨ L.idx (i-1) ≠ L.idx i)
def finish (i : ℕ) := decide (i+1 = w ∨ L.idx i ≠ L.idx (i+1))

def double (hw : 0 < w) : Layout (w*2) (k+1) where
  idx i := if i+1 = w*2 then k else L.idx (i/2)
  first := by rw [ite_eq_right (by omega)]; exact L.first
  last := by rw [ite_eq_left (by omega)]
  bound i hi := by split; omega; exact Nat.lt_succ_of_lt (L.bound _ (by omega))
  adj i hi := by
    rw [ite_eq_right (by omega : i+1 ≠ w*2)]
    split
    · right; rw [show i/2 = w-1 by omega, L.last]
    · by_cases he : (i+1)/2 = i/2
      · exact Or.inl (congrArg _ he)
      · rw [show (i+1)/2 = i/2+1 by omega]; exact L.adj _ (by omega)

theorem left_idx (hw : 0 < w) (i : ℕ) (_hi : i < w) :
    (L.double hw).idx (2*i) = L.idx i := by
  simp [double, show 2*i+1 ≠ w*2 by omega]

theorem right_idx (hw : 0 < w) (i : ℕ) :
    (L.double hw).idx (2*i+1) = if i+1 = w then k else L.idx i := by
  simp only [double, show (2*i+1+1 = w*2) ↔ (i+1 = w) by omega,
    show (2*i+1)/2 = i by omega]

theorem left_start (hw : 0 < w) (i : ℕ) (hi : i < w) :
    (L.double hw).start (2*i) = L.start i := by
  unfold start
  rw [left_idx L hw i hi]
  by_cases h : i = 0
  · simp [h]
  rw [show 2*i-1 = 2*(i-1)+1 by omega, right_idx, ite_eq_right (by omega)]
  simp [h]

theorem left_finish (hw : 0 < w) (i : ℕ) (hi : i < w) :
    (L.double hw).finish (2*i) = decide (i+1 = w) := by
  unfold finish
  rw [left_idx L hw i hi, right_idx]
  have := L.bound i hi
  split <;> simp_all <;> omega

theorem right_start (hw : 0 < w) (i : ℕ) (hi : i < w) :
    (L.double hw).start (2*i+1) = decide (i+1 = w) := by
  unfold start
  simp only [Nat.add_sub_cancel, left_idx L hw i hi, right_idx]
  have := L.bound i hi
  split <;> simp_all; omega

theorem right_finish (hw : 0 < w) (i : ℕ) (hi : i < w) :
    (L.double hw).finish (2*i+1) = L.finish i := by
  unfold finish
  by_cases he : i+1 = w
  · simp [he, show 2*i+1+1 = w*2 by omega]
  rw [right_idx, ite_eq_right he, show 2*i+1+1 = 2*(i+1) by omega, left_idx L hw _ (by omega)]
  simp [he, show 2*(i+1) ≠ w*2 by omega]

theorem single_start (hw : 0 < w) (i : ℕ) : (single w hw).start i = true := by
  cases i <;> simp [start, single]

theorem single_finish (hw : 0 < w) (i : ℕ) : (single w hw).finish i = true := by
  simp [finish, single]

end Layout

end StrictStability.Table.Tape

