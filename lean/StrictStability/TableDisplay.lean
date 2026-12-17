module

public import StrictStability.TableLayout

@[expose] public section

namespace StrictStability.Table.Tape

variable {D C : Type} (M : Rule D C)

/-- A permissible command for every cell in a tape configuration. -/
def Safe (b : Bool) (l : List C) :=
  ∀ c ∈ l, M.stop c = false ∧ ∀ a ∈ M.command c, b = a

def prev (p : C) (l : List C) (j : ℕ) := if j = 0 then p else l.getD (j-1) M.blank

@[simp] theorem sweep_length (p : C) (l : List C) : (sweep M p l).length = l.length := by
  induction l generalizing p <;> simp [sweep, *]

theorem sweep_get (p : C) (l : List C) (j : ℕ) (hj : j < l.length) :
    (sweep M p l).getD j M.blank = M.update (prev M p l j) (l.getD j M.blank)
      (l.getD (j+1) M.blank) := by
  induction l generalizing p j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => cases l <;> simp [sweep, prev, List.getD]
    | succ j =>
      have he := ih a j (by simpa using hj)
      cases j <;> simpa [sweep, prev, List.getD] using he

theorem append_get (l : List C) (j : ℕ) :
    (l ++ [M.blank]).getD j M.blank = l.getD j M.blank := by
  induction l generalizing j with
  | nil => cases j <;> simp [List.getD]
  | cons a l ih => cases j <;> simp [List.getD] at *; apply ih

theorem end_get (l : List C) : l.getD l.length M.blank = M.blank := by simp [List.getD]

variable {w : ℕ}

def display (a h : ℕ → D) (l : List C) (L : Layout w l.length) (b : Bool) (i : ℕ) : Site D C where
  out := a (w+i)
  hist := h (w+i)
  root := false
  first := decide (i = 0)
  last := decide (i+1 = w)
  start := L.start i
  finish := L.finish i
  load := b
  prev := prev M M.sentinel l (L.idx i)
  now := l.getD (L.idx i) M.blank
  next := l.getD (L.idx i+1) M.blank

variable {M} {a h : ℕ → D} {l : List C} {L : Layout w l.length} {b : Bool}

theorem display_local (hs : Safe M b l) (i : ℕ) (hi : i < w) :
    Local M (display M a h l L b i) := by
  have hm : l.getD (L.idx i) M.blank ∈ l := by
    rw [List.getD_eq_getElem _ _ (L.bound i hi)]; apply List.getElem_mem
  refine ⟨rfl, ?_, ?_, hs _ hm⟩
  · simp only [display, decide_eq_true_eq]
    rintro rfl
    simp [Layout.start, L.first, prev]
  · simp only [display, decide_eq_true_eq]
    intro he
    have ht : L.idx i + 1 = l.length := by simpa [← he] using L.last
    simp [Layout.finish, he, ht]

theorem display_across (i : ℕ) (hi : i+1 < w) :
    Across (display M a h l L b i) (display M a h l L b (i+1)) := by
  have he : i+1 ≠ w := hi.ne
  rcases L.adj i hi with hidx | hidx
  · simp [Across, display, Layout.start, Layout.finish, hidx, he]
  · simp [Across, display, Layout.start, Layout.finish, hidx, prev]

end StrictStability.Table.Tape

