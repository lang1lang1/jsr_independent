module

public import StrictStability.TableDisplay

@[expose] public section

namespace StrictStability.Table.Tape

variable {D C : Type} {M : Rule D C} {w k : ℕ} {a h : ℕ → D} {l l' : List C} {b b' : Bool}

def Layout.resize (L : Layout w k) {k' : ℕ} (he : k' = k) : Layout w k' where
  idx := L.idx
  first := L.first
  last := L.last.trans he.symm
  bound i hi := he.symm ▸ L.bound i hi
  adj := L.adj

private theorem children (hh : History a h) (hw : 0 < w) (L : Layout w l.length)
    (R : Layout w k) (hlen : l'.length = k+1) (hend : l'.getD k M.blank = M.blank)
    (hs : ∀ i, R.start i = (b || L.start i)) (hf : ∀ i, R.finish i = (b || L.finish i))
    (hc : ∀ i < w, l'.getD (R.idx i) M.blank = replacement M (display M a h l L b i)) :
    ∃ L' : Layout (w*2) l'.length, ∀ i < w,
      Left M (display M a h l L b i) (display M a h l' L' b' (2*i)) ∧
      Right M (display M a h l L b i) (display M a h l' L' b' (2*i+1)) := by
  refine ⟨(R.double hw).resize hlen, fun i hi => ?_⟩
  have hl : w*2 + 2*i = 2*(w+i) := by omega
  have hr : w*2 + (2*i+1) = 2*(w+i)+1 := by omega
  have he : (2*i = 0) ↔ i = 0 := by omega
  have ht : (2*i+1+1 = w*2) ↔ i+1 = w := by omega
  have hu : 2*i+1 ≠ w*2 := by omega
  have hv := hc i hi
  simp only [display] at hv
  change Left M _ (display M a h l' _ b' _) ∧ Right M _ (display M a h l' _ b' _)
  simp only [Left, Right, display, hl, hr, hh.even, hh.odd, he, ht, hu, Nat.succ_ne_zero,
    Bool.false_eq_true, decide_false, decide_eq_true_eq, false_implies, true_implies, and_true,
    true_and, show ∀ j, ((R.double hw).resize hlen).idx j = (R.double hw).idx j from fun _ => rfl,
    show ∀ j, ((R.double hw).resize hlen).start j = (R.double hw).start j from fun _ => rfl,
    show ∀ j, ((R.double hw).resize hlen).finish j = (R.double hw).finish j from fun _ => rfl,
    R.left_start hw i hi, R.left_finish hw i hi, R.right_start hw i hi, R.right_finish hw i hi,
    R.left_idx hw i hi, R.right_idx, hs, hf, hv]
  split <;> simp_all

theorem display_next (hh : History a h) (hw : 0 < w) (L : Layout w l.length)
    (he : l' = if b then loaded M (List.ofFn fun i : Fin w => h (w+i.val)) else step M l) :
    ∃ L' : Layout (w*2) l'.length, ∀ i < w,
      Left M (display M a h l L b i) (display M a h l' L' b' (2*i)) ∧
      Right M (display M a h l L b i) (display M a h l' L' b' (2*i+1)) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> subst l'
  · apply children hh hw L L
    · simp [step]
    · rw [step, append_get, ← sweep_length M M.sentinel l, end_get]
    · simp
    · simp
    · intro i hi
      rw [step, append_get, sweep_get M _ _ _ (L.bound i hi)]
      rfl
  · apply children hh hw L (Layout.single w hw)
    · simp [loaded]
    · rw [loaded, append_get]; simp [List.getD]
    · simp [Layout.single_start]
    · simp [Layout.single_finish]
    · intro i hi
      rw [loaded, append_get]
      simp [replacement, display, Layout.single, List.getD, hi]

end StrictStability.Table.Tape
