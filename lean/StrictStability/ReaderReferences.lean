module

public import StrictStability.ReaderLocal

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {d : ℕ} {path : ℤ → RawEdge d}

theorem coordinate_sample (h : Admissible src dst emit path) (i : Track d) (F : ℤ → ℤ)
    (hf : ∀ n, F (n+1) = F n + len (path n).1 i) :
    ∃ x c, Around x c ∧ ∀ n, firstSign (path n) i = x (F n) := by
  obtain ⟨x,hx,he⟩ := sample_signs h i
  have hs := shift_fold hx (-F 0)
  obtain ⟨c,hc⟩ := (around_iff _).mp hs
  have eq (n : ℤ) : F n + -F 0 = offset (emit (some i)) path n := by
    have ho (m : ℤ) := offset_succ (emit (some i)) path m
    simp only [emit_length] at ho
    induction n using Int.induction_on with
    | zero => simp [offset]
    | succ n ih => rw [hf,ho]; omega
    | pred n ih =>
      have hf' := hf (-↑n-1)
      have ho' := ho (-↑n-1)
      rw [sub_add_cancel] at hf' ho'
      omega
  exact ⟨_,c,hc,fun n => by rw [he,eq]⟩

structure References (s : Samples path) where
  xy : Signs
  yx : Signs
  yn : Signs
  pcenter : Center
  qcenter : Center
  fcenter : Center
  ap : Around xy pcenter
  aq : Around yx qcenter
  af : Around yn fcenter
  refP : ∀ n, firstSign (path n) (.inl 1) = xy (s.X n + 2*s.Y n)
  refQ : ∀ n, firstSign (path n) (.inl 3) = yx (s.Y n + 2*s.X n)
  refF : ∀ n, firstSign (path n) (.inl 4) = yn (s.Y n + 2*n)

theorem references (h : Admissible src dst emit path) (s : Samples path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) : Nonempty (References s) := by
  obtain ⟨xy,p,ap,hp⟩ := coordinate_sample h (.inl 1) (fun n => s.X n + 2*s.Y n)
    (by intro n; simp [hX,hY,len]; ring)
  obtain ⟨yx,q,aq,hq⟩ := coordinate_sample h (.inl 3) (fun n => s.Y n + 2*s.X n)
    (by intro n; simp [hX,hY,len]; ring)
  obtain ⟨yn,f,af,hf⟩ := coordinate_sample h (.inl 4) (fun n => s.Y n + 2*n)
    (by intro n; simp [hY,len]; ring)
  exact ⟨⟨xy,yx,yn,p,q,f,ap,aq,af,hp,hq,hf⟩⟩

end StrictStability.Reader

