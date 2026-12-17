module

public import StrictStability.ReaderBridge

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {x : Signs} {c : Center}

theorem Around.disjoint (h : Around x c) {r s : ℕ} (hrs : r < s) (k l : ℤ) :
    point c r k ≠ point c s l := by
  intro he
  obtain ⟨p,hp⟩ := h.residue (show r+1 ≤ s+1 by omega)
  obtain ⟨q,hq⟩ : (2:ℤ)^(r+1) ∣ 2^s*(2*l+1) :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ hrs) _
  have hbad : (2:ℤ)^r*(2*k+1) = (2:ℤ)^r*(2*(p+q)) := by
    unfold point at he
    rw [pow_succ] at hp hq
    linear_combination he + hp + hq
  have := mul_left_cancel₀ (by positivity : (2:ℤ)^r ≠ 0) hbad
  omega

theorem Around.layer_unique (h : Around x c) {r s : ℕ} {k l : ℤ}
    (he : point c r k = point c s l) : r = s := by
  rcases lt_trichotomy r s with hlt | heq | hgt
  · exact (h.disjoint hlt k l he).elim
  · exact heq
  · exact (h.disjoint hgt l k he.symm).elim

open Classical in
noncomputable def paint (x : Signs) (c : Center) (bit : ℕ → Bool) (a : ℤ) : Bool :=
  if h : ∃ j, ∃ k, a = point c j k then mulSign (x a) (bit h.choose) else x a

theorem Around.paint_eq (h : Around x c) (bit : ℕ → Bool) (j : ℕ) (k : ℤ) :
    paint x c bit (point c j k) = mulSign (x (point c j k)) (bit j) := by
  have he : ∃ i, ∃ l, point c j k = point c i l := ⟨j,k,rfl⟩
  rw [paint, dite_eq_left he]
  obtain ⟨l,hl⟩ := he.choose_spec
  rw [← h.layer_unique hl]

theorem Around.paint_folds (h : Around x c) (bit : ℕ → Bool) : Paperfolding (paint x c bit) := by
  refine (around_iff _).mpr ⟨c,h.zero,h.digit,fun j k => ?_⟩
  rw [h.paint_eq, h.paint_eq]
  exact (by decide : ∀ a b t, a ≠ b → mulSign a t ≠ mulSign b t) _ _ _ (h.flip j k)

variable {d : ℕ}

/-- A path with no data bits and with only the five reference tracks. -/
abbrev Bare := ℤ → RawEdge 0

variable {path : Bare}

noncomputable def color (s : Samples path) (bits : ℕ → Fin d → Bool) (n : ℤ) : RawEdge d :=
  ⟨(path n).1,fun i => match i with
    | .inl k => (path n).2 (.inl k)
    | .inr (.inl k) => fun j => paint s.x s.c (fun r => bits r k) (s.X n + j.val)
    | .inr (.inr k) => fun j => paint s.y s.b (fun r => bits r k) (s.Y n + j.val)⟩

theorem color_admissible (s : Samples path) (bits : ℕ → Fin d → Bool)
    (ha : Admissible src dst emit path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) :
    Admissible src dst emit (color s bits) := by
  refine ⟨ha.1, ?_⟩
  rintro (_ | (k | k | k))
  · exact ha.2 none
  · exact ha.2 (some (.inl k))
  · refine ⟨_, ⟨s.X, fun n => ?_⟩, s.ax.paint_folds (fun r => bits r k)⟩
    rw [emit_length]; exact ⟨hX n,rfl⟩
  · refine ⟨_, ⟨s.Y, fun n => ?_⟩, s.ay.paint_folds (fun r => bits r k)⟩
    rw [emit_length]; exact ⟨hY n,rfl⟩

theorem color_X (s : Samples path) (bits : ℕ → Fin d → Bool) {n j} (h : s.AtX n j) :
    U (color s bits n) = bits j := by
  obtain ⟨k,hk⟩ := h
  funext i
  change mulSign (hx (path n)) (paint s.x s.c (fun r => bits r i) (s.X n + (↑(0:ℕ) : ℤ))) = _
  rw [s.refX, Nat.cast_zero, add_zero, hk, s.ax.paint_eq]
  exact (by decide : ∀ a b, mulSign a (mulSign a b) = b) _ _

theorem color_Y (s : Samples path) (bits : ℕ → Fin d → Bool) {n j} (h : s.AtY n j) :
    V (color s bits n) = bits j := by
  obtain ⟨k,hk⟩ := h
  funext i
  change mulSign (hy (path n)) (paint s.y s.b (fun r => bits r i) (s.Y n + (↑(0:ℕ) : ℤ))) = _
  rw [s.refY, Nat.cast_zero, add_zero, hk, s.ay.paint_eq]
  exact (by decide : ∀ a b, mulSign a (mulSign a b) = b) _ _

end StrictStability.Reader

