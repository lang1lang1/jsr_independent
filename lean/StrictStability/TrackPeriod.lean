module

public import StrictStability.Direct
public import StrictStability.FoldHierarchy
public import StrictStability.SchurPair

@[expose] public section

/-! Periodicity of an edge path forces periodicity on each track. -/

namespace StrictStability
variable {α : Type*} {f : α → List Bool} {x : ℤ → α} {y : ℤ → Bool}

theorem Emits.periodic (h : Emits f x y) (hf : ∀ a, 0 < (f a).length)
    (n : ℕ) (hn : 0 < n) (hx : Function.Periodic x (n : ℤ)) :
    ∃ m : ℕ, 0 < m ∧ Function.Periodic y (m : ℤ) := by
  obtain ⟨p, hp⟩ := h
  let m := (Expanded f x 0 n).length
  have hlen : n ≤ m := expanded_length hf 0 n
  have he (i : ℤ) : p (i+n) = p i + m := by
    induction i using Int.induction_on with
    | zero => exact (emission_window hp 0 n).1
    | succ i ih => rw [add_right_comm, (hp _).1, ih, hx, (hp _).1]; omega
    | pred i ih =>
      have h1 := (hp (-↑i-1)).1
      have h2 := (hp (-↑i-1+n)).1
      rw [hx, add_right_comm, sub_add_cancel] at h2
      rw [sub_add_cancel] at h1
      omega
  refine ⟨m, hn.trans_le hlen, fun j => ?_⟩
  obtain ⟨i,hi,hj⟩ := offset_cover hf (fun k => (hp k).1) j
  rw [(hp _).1] at hj
  let l : Fin (f (x i)).length := ⟨(j-p i).toNat, by omega⟩
  have hj' : p i + l.val = j := by change p i + ↑(j-p i).toNat = j; omega
  have hw := (hp (i+n)).2
  rw [hx, he, ← (hp i).2, block_length] at hw
  have hh := congrFun (List.ofFn_injective hw) l
  change y (p i + m + l.val) = y (p i + l.val) at hh
  rwa [add_right_comm, hj'] at hh

theorem Admissible.aperiodic {V T : Type*} [Nonempty T] {src dst : α → V} {g : T → α → List Bool}
    (h : Admissible src dst g x) (hf : ∀ j a, 0 < (g j a).length) (n : ℕ) (hn : 0 < n) :
    ¬ Function.Periodic x (n : ℤ) := by
  intro hx
  obtain ⟨j⟩ := ‹Nonempty T›
  obtain ⟨z, he, hz⟩ := h.2 j
  obtain ⟨m, hm, hp⟩ := he.periodic (hf j) n hn hx
  exact hz.aperiodic m hm hp

end StrictStability
