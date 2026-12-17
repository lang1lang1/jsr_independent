module

public import StrictStability.TableTape

@[expose] public section

namespace StrictStability.Table.Tape

variable {D C : Type} {M : Rule D C} {z : ℕ → Site D C}

/-- Read one representative of each logical tape cell, retaining its local triple. -/
def starts (z : ℕ → Site D C) (j : ℕ) : ℕ → List (Site D C)
  | 0 => []
  | n+1 => (if (z j).start then [z j] else []) ++ starts z (j+1) n

def cells (z : ℕ → Site D C) (r : ℕ) := starts z (2^r) (2^r)

def physical (z : ℕ → Site D C) (j : ℕ) (n : ℕ) := List.ofFn fun i : Fin n => z (j+i.val)

private theorem physical_cons (z : ℕ → Site D C) (j n : ℕ) :
    physical z j (n+1) = z j :: physical z (j+1) n := by
  simp [physical, List.ofFn_succ, Nat.add_right_comm, ← Nat.add_assoc]

/-- The two children of one site contribute an updated representative exactly
at loads or old interval starts. The final child contributes the new blank. -/
private theorem children (h : (table M).Solution z) (j n : ℕ) (hj : 0 < j) :
    (starts z (2*j) (2*n+2)).map Site.now =
      (if (z j).load || (z j).start then [replacement M (z j)] else []) ++
      (if (z j).last then [M.blank] else []) ++
      (starts z (2*(j+1)) (2*n)).map Site.now := by
  obtain ⟨_, _, _, hs, _, hn⟩ := (h.2 j).2.1.2 (nonroot h hj)
  obtain ⟨_, _, ht, _, hn'⟩ := (h.2 j).2.2.2.2.2 (nonroot h hj)
  rw [starts, starts, show 2*j+1+1 = 2*(j+1) by omega]
  rw [List.map_append, List.map_append, hs, ht]
  cases h₁ : ((z j).load || (z j).start) <;> cases h₂ : (z j).last <;> simp [hn, hn', h₂]

private theorem step_segment (h : (table M).Solution z) (r j n : ℕ) (hl : 2^r ≤ j)
    (hu : j+n+1 = 2^(r+1)) :
    (starts z (2*j) (2*(n+1))).map Site.now =
      (if (z (2^r)).load then physical z j (n+1) else starts z j (n+1)).map (replacement M) ++
      [M.blank] := by
  induction n generalizing j with
  | zero =>
    have hj := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2:ℕ))) hl
    have he := (boundaries h r j hl (by omega)).2.mpr hu
    rw [Nat.mul_succ, children h j 0 hj, he, common_load h r j hl (by omega)]
    cases hL : (z (2^r)).load <;> cases hS : (z j).start <;>
      simp [physical, starts, hS]
  | succ n ih =>
    have hj := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2:ℕ))) hl
    have he : (z j).last = false := Bool.eq_false_iff.mpr fun ht => by
      have := (boundaries h r j hl (by omega)).2.mp ht; omega
    rw [Nat.mul_succ, children h j (n+1) hj, he, common_load h r j hl (by omega),
      ih (j+1) (by omega) (by omega)]
    cases hL : (z (2^r)).load <;> cases hS : (z j).start <;> simp [physical_cons, starts, hS]

/-- Complete row update. During a load every physical site supplies one input symbol.
During a normal step each old logical cell supplies exactly one updated content. -/
theorem row_update (h : (table M).Solution z) (r : ℕ) :
    (cells z (r+1)).map Site.now =
      (if (z (2^r)).load then physical z (2^r) (2^r) else cells z r).map (replacement M) ++
      [M.blank] := by
  have hp : 0 < 2^r := Nat.pow_pos (by decide)
  have hh := step_segment h r (2^r) (2^r-1) le_rfl (by rw [pow_succ]; omega)
  rw [Nat.sub_add_cancel hp] at hh
  unfold cells
  rw [pow_succ', hh]

private theorem mem_starts {j n : ℕ} {s : Site D C} (hs : s ∈ starts z j n) :
    ∃ k, j ≤ k ∧ k < j+n ∧ z k = s ∧ s.start = true := by
  induction n generalizing j with
  | zero => simp [starts] at hs
  | succ n ih =>
    rw [starts, List.mem_append] at hs
    rcases hs with hh | hh
    · split at hh
      · rename_i ht
        rw [List.mem_singleton] at hh
        exact ⟨j, le_rfl, by omega, hh.symm, hh ▸ ht⟩
      · contradiction
    obtain ⟨k, hk, hu, he⟩ := ih hh
    exact ⟨k, by omega, by omega, he⟩

theorem cell_command (h : (table M).Solution z) (r : ℕ) {s : Site D C} (hs : s ∈ cells z r) :
    s.load = (z (2^r)).load ∧ M.stop s.now = false ∧
      ∀ b ∈ M.command s.now, (z (2^r)).load = b := by
  obtain ⟨k, hk, hu, rfl, _⟩ := mem_starts hs
  have hl := common_load h r k hk (by rw [pow_succ]; omega)
  have hh := (local_at h (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2:ℕ))) hk)).2.2.2
  exact ⟨hl, hh.1, fun b hb => hl.symm.trans (hh.2 b hb)⟩

theorem ordinary (h : (table M).Solution z) (r : ℕ) (hn : (z (2^r)).load = false) :
    (cells z (r+1)).map Site.now =
      (cells z r).map (fun s => M.update s.prev s.now s.next) ++ [M.blank] := by
  rw [row_update h, hn]
  congr 1
  apply List.map_congr_left
  intro s hs
  simp [replacement, (cell_command h r hs).1, hn]

theorem reload (h : (table M).Solution z) (r : ℕ) (hl : (z (2^r)).load = true) :
    (cells z (r+1)).map Site.now =
      (List.ofFn fun i : Fin (2^r) => M.input (decide (i.val = 0)) (z (2^r+i.val)).hist) ++
      [M.blank] := by
  rw [row_update h, hl]
  simp only [↓reduceIte, physical, List.map_ofFn]
  congr 2
  funext i
  have ht : 2^r + i.val < 2^(r+1) := by rw [pow_succ]; omega
  have he := (boundaries h r _ (Nat.le_add_right _ i.val) ht).1
  have hf : (z (2^r+i.val)).first = decide (i.val = 0) := by
    rw [Bool.eq_iff_iff, he, decide_eq_true_eq]; omega
  simp [replacement, common_load h r _ (Nat.le_add_right _ _) ht, hl, hf]

end StrictStability.Table.Tape


