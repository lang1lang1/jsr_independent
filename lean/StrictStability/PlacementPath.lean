module

public import StrictStability.PlacementRows

@[expose] public section

/-! Consecutive emissions on the five linear forms of the physical coordinates. -/

namespace StrictStability.Reader.Placement
open Fold
noncomputable section

def form (i : Fin 5) (u v w : ℤ) := ![u,u+2*v,v,v+2*u,v+2*w] i

def center (i : Fin 5) : Center := fun j => form i (A j) (B j) (c j)

theorem center_ok (i : Fin 5) : Coherent (center i) := by
  fin_cases i
  · exact ca
  · exact line_coherent ca cb true
  · exact cb
  · exact line_coherent cb ca true
  · exact line_coherent cb cc true

def pos (i : Fin 5) (n : ℤ) := form i (X n) (Y n) n

def track (i : Fin 5) := seq (center i) fun _ => true

theorem track_folds (i : Fin 5) : Around (track i) (canon (center i)) := around (center_ok i) _

def path : Bare := fun n => ⟨choice n,fun i => match i with
  | .inl k => fun t => track k (pos k n + t.val)
  | .inr (.inl k) | .inr (.inr k) => Fin.elim0 k⟩

theorem sample (i : Fin 5) (n : ℤ) : firstSign (path n) (.inl i) = track i (pos i n) := by
  change track i (pos i n + (↑(0 : ℕ) : ℤ)) = _; simp

theorem sign_at {i : Fin 5} {n : ℤ} {j : ℕ} {t : ℤ} (hs : Spot (center i) j t (pos i n)) :
    firstSign (path n) (.inl i) = χ t := by
  rw [sample,track,read (center_ok i) _ hs]; cases χ t <;> rfl

theorem path_ok : Admissible src dst emit path := by
  refine ⟨join,?_⟩
  rintro (_ | (i|i|i))
  · refine ⟨x,⟨id,fun n => ?_⟩,(around_iff _).mpr ⟨c,hc⟩⟩
    simp [emit,block,List.ofFn_succ,path,choice]
  · refine ⟨track i,⟨pos i,fun n => ?_⟩,(around_iff _).mpr ⟨_,track_folds i⟩⟩
    rw [emit_length]
    refine ⟨?_,rfl⟩
    change pos i (n+1) = pos i n + @len 0 (choice n) (.inl i)
    fin_cases i <;> simp [pos,form,X_step,Y_step,len] <;> ring
  · exact Fin.elim0 i
  · exact Fin.elim0 i

def samples : Samples path where
  X := X
  Y := Y
  x := track 0
  y := track 2
  c := canon A
  b := canon B
  u := Fin.elim0
  v := Fin.elim0
  ax := track_folds 0
  ay := track_folds 2
  au i := Fin.elim0 i
  av i := Fin.elim0 i
  refX := sample 0
  refY := sample 2
  dataX _ i := Fin.elim0 i
  dataY _ i := Fin.elim0 i

theorem align_iff (j : ℕ) (n : ℤ) : Aligned c (2*j) n ↔ Near A (X n) j ∧ Near B (Y n) j := by
  rw [Aligned,pow_mul,show (2:ℤ)^2 = 4 by decide]
  exact origin_iff path_ok samples X_step Y_step hc j n

theorem plane_ok : Plane samples c := by
  refine ⟨hc,ha,hX,hY,basis,fun j n => ?_,path_digits path_ok samples X_step Y_step⟩
  rw [align_iff]
  exact ⟨fun h => ⟨h.1.change (canon_same A).symm,h.2.change (canon_same B).symm⟩,
    fun h => ⟨h.1.change (canon_same A),h.2.change (canon_same B)⟩⟩

end
end StrictStability.Reader.Placement
