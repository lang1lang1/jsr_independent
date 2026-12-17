module

public import StrictStability.Radius

@[expose] public section

/-! The five-dimensional clock in the direct construction. -/

open Matrix
noncomputable section
namespace StrictStability.Clock

abbrev V := Fin 5 → ℝ
abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ

def b (t : ℝ) := 1 - t ^ 2

def M (t : ℝ) : Mat :=
  !![b t, 0, 0, 0, 0;
     0, 1/2, t/2, 0, 0;
     0, 0, b t/2, 0, 0;
     0, 0, 0, 1/4, 1/4;
     0, 0, 0, 0, b t/4]

def u : V := ![1, 0, 1, 0, 1]
def ell : V := ![1, 2, 0, -1, 0]
def P : Mat := vecMulVec u ell

def F (t : ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, b t ^ i

def state (t : ℝ) (m : ℕ) : V :=
  ![b t ^ m, (1/2 : ℝ)^m * t * F t m, (1/2 : ℝ)^m * b t ^ m,
    (1/4 : ℝ)^m * F t m, (1/4 : ℝ)^m * b t ^ m]

theorem F_succ (t : ℝ) (m : ℕ) : F t (m+1) = F t m + b t ^ m :=
  Finset.sum_range_succ _ _

set_option maxRecDepth 4000 in
theorem step (t : ℝ) (m : ℕ) : M t *ᵥ state t m = state t (m+1) := by
  funext i
  fin_cases i <;>
    simp [M, state, mulVec, dotProduct, Fin.sum_univ_succ, F_succ, pow_succ] <;> ring

theorem orbit (t : ℝ) (m : ℕ) : (M t ^ m) *ᵥ u = state t m := by
  induction m with
  | zero => simp [state, F, u]
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, step]

/-- The weight between two successive marks at distance `m`. -/
def readout (t : ℝ) (m : ℕ) : ℝ := ell ⬝ᵥ ((M t ^ m) *ᵥ u)

theorem geom (t : ℝ) (m : ℕ) : b t ^ m = 1 - F t m * t ^ 2 := by
  have h := geom_sum_mul (b t) m
  change F t m * (b t - 1) = b t ^ m - 1 at h
  rw [show b t - 1 = -(t ^ 2) by unfold b; ring] at h
  linarith

theorem readout_eq (t : ℝ) (m : ℕ) :
    readout t m = 1 - F t m * (t - (1/2 : ℝ)^m) ^ 2 := by
  rw [readout, orbit]
  simp [ell, state, dotProduct, Fin.sum_univ_succ]
  rw [show (4 : ℝ)^m = ((2 : ℝ)^m)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num,
    ← inv_pow ((2 : ℝ)^m) 2, geom]
  ring

theorem reset (t : ℝ) (m : ℕ) : P * M t ^ m * P = readout t m • P := by
  rw [mul_assoc, P, mul_vecMulVec, vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec, readout, mul_left_comm]

theorem b_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) : 0 < b t ∧ b t ≤ 1 := by
  unfold b
  constructor <;> nlinarith [sq_nonneg t]

theorem F_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) {m : ℕ} (hm : 0 < m) :
    0 < F t m ∧ F t m ≤ m := by
  obtain ⟨hb, hb'⟩ := b_bounds ht hu
  constructor
  · exact Finset.sum_pos (fun i _ => pow_pos hb i) ⟨0, Finset.mem_range.mpr hm⟩
  · calc
      F t m ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ hb.le hb'
      _ = _ := by simp

theorem readout_range {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) {m : ℕ} (hm : 0 < m) :
    0 ≤ readout t m ∧ readout t m ≤ 1 := by
  obtain ⟨hf, hf'⟩ := F_bounds ht hu hm
  rw [readout_eq]
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (by positivity)⟩
  have hx : 0 < (1/2 : ℝ)^m := by positivity
  rcases le_total ((1/2 : ℝ)^m) t with h | h
  · have hb := pow_nonneg (b_bounds ht hu).1.le m
    rw [geom] at hb
    exact (mul_le_mul_of_nonneg_left (by nlinarith : (t - (1/2 : ℝ)^m)^2 ≤ t^2) hf.le).trans
      (by linarith)
  · have hpow : (m : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hx' : (1/2 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _ ≤ (m : ℝ) * (1/2 : ℝ)^m := mul_le_mul hf' (by nlinarith) (sq_nonneg _) (by positivity)
      _ ≤ (2 : ℝ)^m * (1/2 : ℝ)^m := mul_le_mul_of_nonneg_right hpow hx.le
      _ = 1 := by rw [← mul_pow]; norm_num

theorem readout_eq_one_iff {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) {m : ℕ} (hm : 0 < m) :
    readout t m = 1 ↔ t = (1/2 : ℝ)^m := by
  have hf := (F_bounds ht hu hm).1.ne'
  rw [readout_eq]
  simp [sub_eq_self, hf, sub_eq_zero]

end StrictStability.Clock
