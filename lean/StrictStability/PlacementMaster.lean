module

public import StrictStability.PlacementFolding

@[expose] public section

/-! Master signs, phases, and the two physical coordinates for the chosen origin. -/

namespace StrictStability.Reader.Placement
open Fold
noncomputable section

def c (k : ℕ) : ℤ := third ((k+1)/2)

@[simp] theorem c_even (j : ℕ) : c (2*j) = third j := by simp [c,show (2*j+1)/2 = j by omega]
@[simp] theorem c_odd (j : ℕ) : c (2*j+1) = third (j+1) := by simp [c,show (2*j+1+1)/2 = j+1 by omega]

theorem c_digit (j : ℕ) : c (j+1) = c j ∨ c (j+1) = c j + 2^j := by
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with h|h
  · generalize j/2 = k at h; subst j; right; rw [c_odd,c_even,third,pow_mul]; rfl
  · generalize j/2 = k at h; subst j; left; rw [show 2*k+1+1 = 2*(k+1) by omega,c_even,c_odd]

theorem cc : Coherent c := by
  intro j k h
  induction k,h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rcases c_digit k with h|h
    · rwa [h]
    · rw [h,add_sub_right_comm]; exact dvd_add ih (pow_dvd_pow _ hk)

theorem c_norm : canon c = c := by
  funext j
  apply Int.emod_eq_of_lt
  · induction j with
    | zero => decide
    | succ j ih => rcases c_digit j with h|h <;> rw [h] <;> positivity
  · induction j with
    | zero => decide
    | succ j ih => have hp : 0 < (2:ℤ)^j := by positivity
                   rcases c_digit j with h|h <;> rw [h,pow_succ] <;> omega

def σ (k : ℕ) := decide (k % 2 = 0 ∨ k = 1)
def x := seq c σ

theorem hc : Around x c := by simpa only [c_norm,x] using around cc σ

def forward : ℕ → Bool
  | 0 => true
  | n+1 => mulSign (forward n) (x (.ofNat n))

def back : ℕ → Bool
  | 0 => x (-1)
  | n+1 => mulSign (back n) (x (.negSucc (n+1)))

def state : ℤ → Bool
  | .ofNat n => forward n
  | .negSucc n => back n

theorem state_step (n : ℤ) : state (n+1) = mulSign (state n) (x n) := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact (by decide : ∀ a, true = mulSign a a) _
    | succ n => exact (by decide : ∀ a b, a = mulSign (mulSign a b) b) _ _

def phase (n : ℤ) : Phase := ⟨((n-1)%4).toNat,by omega⟩

theorem phase_step (n : ℤ) : phase (n+1) = phase n + 1 := by
  apply Fin.ext; rw [Fin.val_add]; change _ = (_ + 1) % 4; unfold phase; simp; omega

def choice (n : ℤ) : Choice := ((phase n,state n),x n)

def X := offset (fun p => List.replicate (deltaX p) true) choice
def Y := offset (fun p => List.replicate (deltaY p) true) choice

theorem X_step (n : ℤ) : X (n+1) = X n + deltaX (choice n) := by simp [X,offset_succ]
theorem Y_step (n : ℤ) : Y (n+1) = Y n + deltaY (choice n) := by simp [Y,offset_succ]

def a (n : ℤ) := signZ (target (choice n)).2

theorem join (n : ℤ) : target (choice n) = (choice (n+1)).1 := by
  simp [target,choice,phase_step,state_step]

theorem ha : Cumulative x a := by
  refine ⟨fun n => signZ_sq _,fun n => ?_⟩
  rw [a,a,join n]; exact signZ_mul _ _

def temp : Bare := fun n => ⟨choice n, fun _ _ => true⟩

theorem hX : Axis a (residual X) :=
  path_axis (path := temp) join deltaX X_step (by decide)

theorem hY : Axis a (residual Y) :=
  path_axis (path := temp) join deltaY Y_step (by decide)

def A := origin X c
def B := origin Y c

theorem ca : Coherent A := fun _ _ h => ha.origin_compatible hc hX h
theorem cb : Coherent B := fun _ _ h => ha.origin_compatible hc hY h

theorem alignedX {j : ℕ} {n : ℤ} (hn : Aligned c (2*j) n) : Near A (X n) j := ha.at_origin hc hX hn
theorem alignedY {j : ℕ} {n : ℤ} (hn : Aligned c (2*j) n) : Near B (Y n) j := ha.at_origin hc hY hn

end
end StrictStability.Reader.Placement

