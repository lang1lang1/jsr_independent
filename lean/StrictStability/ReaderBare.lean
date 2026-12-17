module

public import StrictStability.ReaderPaint

@[expose] public section

namespace StrictStability.Reader

variable {d : ℕ} {path : ℤ → RawEdge d}

/-- Forget the data tracks without changing the reference coordinates. -/
def bare (path : ℤ → RawEdge d) : Bare := fun n => ⟨(path n).1, fun i => match i with
  | .inl k => (path n).2 (.inl k)
  | .inr (.inl k) | .inr (.inr k) => Fin.elim0 k⟩

theorem bare_admissible (ha : Admissible src dst emit path) :
    Admissible src dst emit (bare path) := by
  refine ⟨ha.1, ?_⟩
  rintro (_ | (k | k | k))
  · exact ha.2 none
  · exact ha.2 (some (.inl k))
  · exact Fin.elim0 k
  · exact Fin.elim0 k

def Samples.bare (s : Samples path) : Samples (Reader.bare path) where
  X := s.X
  Y := s.Y
  x := s.x
  y := s.y
  c := s.c
  b := s.b
  u := Fin.elim0
  v := Fin.elim0
  ax := s.ax
  ay := s.ay
  au k := Fin.elim0 k
  av k := Fin.elim0 k
  refX := s.refX
  refY := s.refY
  dataX _ k := Fin.elim0 k
  dataY _ k := Fin.elim0 k

theorem sound_of_bare (h : SoundGeometry 0) (d : ℕ) : SoundGeometry d := by
  intro path ha h1 h3 ht s hX hY
  obtain ⟨c,hc,hg⟩ := h (bare path) (bare_admissible ha) h1 h3 ht s.bare hX hY
  exact ⟨c,hc,hg.dense,hg.root,hg.cases,hg.witnesses⟩

/-- For constructing a reader it suffices to place the five reference tracks once. -/
def ReferencePath : Prop := ∃ path : Bare, Admissible src dst emit path ∧ ∃ s : Samples path,
  (∀ n, s.X (n+1) = s.X n + deltaX (path n).1) ∧
  (∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) ∧
  ∀ n j, layerAt third n = some j →
    ((path n).1.1.1 = 1 → typeA (path n)) ∧ ((path n).1.1.1 = 3 → typeB (path n)) ∧
    ((typeA (path n) ∧ s.AtX n j ∧
      (neighborTest (path n) → ∃ k, s.AtY n k ∧ (k = j+1 ∨ k = j+2)) ∧
      (childTest (path n) → ∃ k, s.AtY n k ∧ (k = 2*j ∨ k = 2*j+1 ∨ k = 2*j+2))) ∨
    (typeB (path n) ∧ s.AtY n j) ∨
    (typeC (path n) ∧ s.AtX n j ∧ s.AtY n j ∧ firstSign (path n) (.inl 4) = hy (path n) ∧
      ((path n).1.1.1 = 2 → j = 0)))

theorem placement_of_reference (h : ReferencePath) (d : ℕ) : PlacementGeometry d := by
  obtain ⟨path,ha,s,hX,hY,hp⟩ := h
  intro bits
  refine ⟨color s bits, color_admissible s bits ha hX hY, fun n j hj => ?_⟩
  obtain ⟨h1,h3,ht⟩ := hp n j hj
  refine ⟨h1,h3,?_⟩
  rcases ht with ⟨ha,hx,hn,hc⟩ | ⟨hb,hy⟩ | ⟨hc,hx,hy,hf,hr⟩
  · refine .inl ⟨ha,color_X s bits hx,fun he => ?_,fun he => ?_⟩
    · obtain ⟨k,hk,hd⟩ := hn he
      exact ⟨k,color_Y s bits hk,hd⟩
    · obtain ⟨k,hk,hd⟩ := hc he
      exact ⟨k,color_Y s bits hk,hd⟩
  · exact .inr (.inl ⟨hb,color_Y s bits hy⟩)
  · exact .inr (.inr ⟨hc,(color_X s bits hx).trans (color_Y s bits hy).symm,
      color_X s bits hx,hf,hr⟩)

end StrictStability.Reader

