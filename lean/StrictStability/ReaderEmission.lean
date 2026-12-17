module

public import StrictStability.ReaderSamples
public import StrictStability.Incidence
public import StrictStability.FoldHierarchy

@[expose] public section

namespace StrictStability.Reader
open Fold

/-- Changing the origin of a two-sided concatenation preserves the folding hierarchy. -/
theorem shift_fold {y : Signs} (hy : Paperfolding y) (a : ℤ) : Paperfolding (fun i => y (i+a)) := by
  let P : Signs → Prop := fun x => ∃ z k, Paperfolding z ∧ x = fun i => z (i+k)
  refine paperfolding_of_descent P ?_ ⟨y,a,hy,rfl⟩
  rintro _ ⟨z,k,hz,rfl⟩
  obtain ⟨r, _, hr, hs⟩ := hz.peel
  let t := (r-k)%2
  let q := (t+k-r)/2
  have he : t+k = r+2*q := by unfold q t; omega
  refine ⟨t, by unfold t; omega, fun i => ?_, retained z r, q, hs, ?_⟩
  · have h := hr (i+q)
    unfold hit at *
    dsimp
    rwa [show t+2*i+1+k = r+2*(i+q)+1 by omega,
      show t+2*i+1+2+k = r+2*(i+q)+1+2 by omega]
  · funext i
    simp only [retained]
    rw [show t+2*i+k = r+2*(i+q) by omega]

variable {d : ℕ}

def emit : Option (Track d) → RawEdge d → List Bool
  | none, e => [e.1.2]
  | some i, e => List.ofFn (e.2 i)

def src (e : RawEdge d) : Vertex := e.1.1
def dst (e : RawEdge d) : Vertex := target e.1

theorem emit_length (i : Track d) (e : RawEdge d) : (emit (some i) e).length = len e.1 i :=
  List.length_ofFn

theorem emit_pos (i : Option (Track d)) (e : RawEdge d) : 0 < (emit i e).length := by
  cases i with
  | none => simp [emit]
  | some i => rw [emit_length]; exact (lengths e.1 i).1

variable {path : ℤ → RawEdge d}

/-- The canonical offset removes the arbitrary choice of where an emission starts. -/
theorem sample_signs (h : Admissible src dst emit path) (i : Track d) :
    ∃ y, Paperfolding y ∧ ∀ n, firstSign (path n) i = y (offset (emit (some i)) path n) := by
  obtain ⟨y, ⟨p, hp⟩, hy⟩ := h.2 (some i)
  have he (n : ℤ) : p n = offset (emit (some i)) path n + p 0 := by
    induction n using Int.induction_on with
    | zero => simp [offset]
    | succ n ih => rw [(hp _).1, ih, offset_succ]; omega
    | pred n ih =>
      have he' := (hp (-↑n-1)).1
      have he'' := offset_succ (emit (some i)) path (-↑n-1)
      rw [sub_add_cancel] at he' he''
      omega
  refine ⟨_, shift_fold hy (p 0), fun n => ?_⟩
  rw [← he]
  have hblock := (hp n).2
  have hfirst := congrArg (fun l => l[0]?) hblock
  simpa [block, emit, firstSign, show 0 < len (path n).1 i from (lengths _ _).1] using hfirst.symm

private theorem offset_eq {α : Type} (f g : α → List Bool) (h : ∀ e, (f e).length = (g e).length)
    (x : ℤ → α) (n : ℤ) : offset f x n = offset g x n := by
  induction n using Int.induction_on with
  | zero => simp [offset]
  | succ n ih => rw [offset_succ, offset_succ, ih, h]
  | pred n ih =>
    have hf := offset_succ f x (-↑n-1)
    have hg := offset_succ g x (-↑n-1)
    rw [sub_add_cancel, h] at hf
    rw [sub_add_cancel] at hg
    omega

/-- The common step lengths permit all the data tracks on an axis to be sampled
at exactly the reference coordinate. -/
theorem samples_of_admissible (h : Admissible src dst emit path) :
    ∃ s : Samples path, (∀ n, s.X (n+1) = s.X n + deltaX (path n).1) ∧
      (∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) := by
  obtain ⟨x,hx,hex⟩ := sample_signs h (.inl 0)
  obtain ⟨y,hy,hey⟩ := sample_signs h (.inl 2)
  obtain ⟨c,hc⟩ := (around_iff x).mp hx
  obtain ⟨b,hb⟩ := (around_iff y).mp hy
  choose u hu heu using fun i => sample_signs h (.inr (.inl i))
  choose v hv hev using fun i => sample_signs h (.inr (.inr i))
  refine ⟨⟨_, _, x, y, u, v, c, b, hc, hb, hu, hv, hex, hey, ?_, ?_⟩, ?_, ?_⟩
  · intro n i
    rw [heu, offset_eq _ (emit (some (.inl 0))) (fun e => by rw [emit_length, emit_length]; rfl)]
  · intro n i
    rw [hev, offset_eq _ (emit (some (.inl 2))) (fun e => by rw [emit_length, emit_length]; rfl)]
  · intro n
    simpa [emit_length, len] using offset_succ (emit (some (.inl 0))) path n
  · intro n
    simpa [emit_length, len] using offset_succ (emit (some (.inl 2))) path n

end StrictStability.Reader


