module

public import StrictStability.TableRows

@[expose] public section

namespace StrictStability.Table.Tape

variable {D C : Type} (M : Rule D C)

/-- Simultaneous update of a finite tape, using the preceding symbol as the left boundary. -/
def sweep (p : C) : List C → List C
  | [] => []
  | a :: l => M.update p a (l.headD M.blank) :: sweep a l

def step (l : List C) := sweep M M.sentinel l ++ [M.blank]

def tape (z : ℕ → Site D C) (r : ℕ) := (cells z r).map Site.now

def loaded (l : List D) :=
  (List.ofFn fun i : Fin l.length => M.input (decide (i.val = 0)) (l.get i)) ++ [M.blank]

variable {M} {z : ℕ → Site D C}

private theorem sweep_suffix (h : (table M).Solution z) (r j n : ℕ) (hl : 2^r ≤ j)
    (hu : j+n+1 = 2^(r+1)) :
    let l := z j :: starts z (j+1) n
    l.map (fun s => M.update s.prev s.now s.next) = sweep M (z j).prev (l.map Site.now) := by
  induction n generalizing j with
  | zero =>
    have hj := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2:ℕ))) hl
    have he := (boundaries h r j hl (by omega)).2.mpr hu
    have hb := ((local_at h hj).2.2.1 he).2
    simp [starts, sweep, hb]
  | succ n ih =>
    obtain ⟨_, ht, hf, hh⟩ := across h r j hl (by omega)
    have hi := ih (j+1) (by omega) (by omega)
    cases he : (z j).finish with
    | false =>
      obtain ⟨h₁,h₂,h₃⟩ := hf he
      simp only [starts, ← ht, he, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.map_cons, h₁,h₂,h₃]
      exact hi
    | true =>
      obtain ⟨h₁,h₂⟩ := hh he
      simp only [starts, ← ht, he, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, sweep, List.headD_cons, h₁, h₂]
      apply congrArg (List.cons _)
      simpa only [List.map_cons, sweep] using hi

/-- Horizontal overlap identifies the cached triples with actual logical neighbors. -/
theorem tape_step (h : (table M).Solution z) (r : ℕ) (hn : (z (2^r)).load = false) :
    tape z (r+1) = step M (tape z r) := by
  have hp : 0 < 2^r := Nat.pow_pos (by decide)
  have hh := sweep_suffix h r (2^r) (2^r-1) le_rfl (by rw [pow_succ]; omega)
  have hf := (boundaries h r (2^r) le_rfl (by rw [pow_succ]; omega)).1.mpr rfl
  obtain ⟨hs,hb⟩ := (local_at h hp).2.1 hf
  have he : cells z r = z (2^r) :: starts z (2^r+1) (2^r-1) := by
    unfold cells
    conv => lhs; arg 3; rw [← Nat.sub_add_cancel hp]
    rw [starts, hs]; simp
  unfold tape step
  rw [ordinary h r hn, he]
  rw [hb] at hh
  exact congrArg (· ++ [M.blank]) hh

theorem tape_load (h : (table M).Solution z) (r : ℕ) (hl : (z (2^r)).load = true) :
    tape z (r+1) = loaded M (row (fun j => (z j).hist) r) := by
  rw [tape, reload h r hl]
  unfold loaded row
  congr 1
  apply List.ext_getElem
  · simp
  · intros; simp

/-- The decision made by a terminating tape computation is observed at the head. -/
def Checks (M : Rule D C) (reject : List D → Prop) : Prop :=
  ∀ l : List D, l ≠ [] → ∃ n : ℕ,
    (∀ i < n, ∃ c ∈ (step M)^[i] (loaded M l), M.command c = some false) ∧
    (reject l → ∃ c ∈ (step M)^[n] (loaded M l), M.stop c = true) ∧
    (¬ reject l → ∃ c ∈ (step M)^[n] (loaded M l), M.command c = some true)

private theorem observe (h : (table M).Solution z) (r : ℕ) {c : C} (hc : c ∈ tape z r) :
    M.stop c = false ∧ ∀ b, M.command c = some b → (z (2^r)).load = b := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
  exact (cell_command h r hs).2

/-- A loaded computation in an infinite table can never reject and must eventually reload. -/
theorem next_load {reject : List D → Prop} (hm : Checks M reject) (h : (table M).Solution z)
    (r : ℕ) (hl : (z (2^r)).load = true) :
    ¬ reject (row (fun j => (z j).hist) r) ∧ ∃ s > r, (z (2^s)).load = true := by
  let l := row (fun j => (z j).hist) r
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by simp [l, row])
  obtain ⟨n,hstep,hstop,hreload⟩ := hm l hne
  have sim (i : ℕ) (hi : i ≤ n) : tape z (r+1+i) = (step M)^[i] (loaded M l) := by
    induction i with
    | zero => exact tape_load h r hl
    | succ i ih =>
      have hs := ih (by omega)
      obtain ⟨c,hc,hb⟩ := hstep i hi
      rw [← hs] at hc
      rw [← Nat.add_assoc, tape_step h _ ((observe h _ hc).2 false hb), hs,
        Function.iterate_succ_apply']
  have he := sim n le_rfl
  rw [← he] at hstop hreload
  have ha : ¬ reject l := by
    intro hx
    obtain ⟨c,hc,hb⟩ := hstop hx
    exact Bool.noConfusion (hb.symm.trans (observe h _ hc).1)
  obtain ⟨c,hc,hb⟩ := hreload ha
  exact ⟨ha, _, by omega, (observe h _ hc).2 true hb⟩

theorem passes {reject : List D → Prop} (hm : Checks M reject) (h : (table M).Solution z) :
    (∀ n, ∃ r, (z (2^r)).load = true ∧ n ≤ 2^r) ∧
    ∀ r, (z (2^r)).load = true → ¬ reject (row (fun j => (z j).hist) r) := by
  refine ⟨?_, fun r hr => (next_load hm h r hr).1⟩
  have above (n : ℕ) : ∃ r ≥ n, (z (2^r)).load = true := by
    induction n with
    | zero => exact ⟨0, le_rfl, (initial h).2.2⟩
    | succ n ih =>
      obtain ⟨r,hr,hl⟩ := ih
      obtain ⟨s,hs,he⟩ := (next_load hm h r hl).2
      exact ⟨s,by omega,he⟩
  intro n
  obtain ⟨r,hr,hl⟩ := above n
  exact ⟨r,hl,hr.trans Nat.lt_two_pow_self.le⟩

end StrictStability.Table.Tape
