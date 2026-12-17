module

public import StrictStability.FoldRealization

@[expose] public section

/-! Reversal symmetry for a rank-one reset plus a scalar multiple of one matrix. -/

noncomputable section
namespace StrictStability.Fold.Companion
open Matrix
variable {K : Type*} [Field K] {d : ℕ} [NeZero d]

def reset (b : Vec d K) : Mat d K := vecMulVec b (Pi.single 0 1)

def driver (a : Vec d K) (r : K) := step a 0 r 1

theorem step_linear (a b : Vec d K) (r t : K) :
    step a b r t = reset b + t • driver a r := by
  apply Matrix.mulVec_injective
  funext v i
  rw [step_apply, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, driver, step_apply,
    reset, vecMulVec_mulVec]
  simp [single_dotProduct, mul_assoc]

def scalar (b : Vec d K) (M : Mat d K) := (M *ᵥ b) 0

theorem split_reset (b : Vec d K) (U V : Mat d K) :
    scalar b (U * reset b * V) = scalar b U * scalar b V := by
  rw [scalar, ← mulVec_mulVec, reset, mul_vecMulVec, vecMulVec_mulVec]
  simp [scalar]

theorem split_step (a b : Vec d K) (r t : K) (U V : Mat d K) :
    scalar b (U * step a b r t * V) = scalar b U * scalar b V + t * scalar b (U * driver a r * V) := by
  rw [step_linear, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← split_reset]
  simp [scalar, add_mulVec, smul_mulVec]

theorem reverse_aux (a b : Vec d K) (r : K) (w : List K) (i j : ℕ) :
    scalar b (driver a r ^ i * (w.map (step a b r)).reverse.prod * driver a r ^ j) =
    scalar b (driver a r ^ j * (w.map (step a b r)).prod * driver a r ^ i) := by
  induction w generalizing i j with
  | nil => simp [← pow_add, Nat.add_comm i j]
  | cons t w ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one,
      List.prod_cons]
    rw [← mul_assoc, split_step, ← mul_assoc (driver a r ^ j) (step a b r t),
      mul_assoc (driver a r ^ j * step a b r t), split_step]
    have h₁ := ih i 0
    simp only [pow_zero, mul_one, one_mul] at h₁
    rw [h₁, mul_comm (scalar b ((w.map (step a b r)).prod * driver a r ^ i)),
      mul_assoc _ (driver a r) (driver a r ^ j), ← pow_succ', ih i (j+1), pow_succ]
    simp only [mul_assoc]

theorem reverse (a b : Vec d K) (r : K) (w : List K) :
    scalar b (w.reverse.map (step a b r)).reverse.prod = scalar b (w.map (step a b r)).reverse.prod := by
  simpa using (reverse_aux a b r w 0 0).symm

theorem reverse_entry (f : Form K) (r : K) {x y : ℕ → K} (hx : ∀ i, x i ^ 2 = 1)
    (hy : ∀ i, y i ^ 2 = 1) (n : ℕ)
    (hxy : ((List.range n).map (fun j => x (j+1))).reverse =
      (List.range n).map (fun j => y (j+1))) :
    entry (f.kernel (r^2)) x n = entry (f.kernel (r^2)) y n := by
  have h := reverse (f.a (r^2)) f.b r ((List.range n).map (fun j => x (j+1)))
  rw [hxy] at h
  rw [← f.matrix_entry r hx, ← f.matrix_entry r hy]
  simpa only [scalar, product, List.map_map, Function.comp_def] using h.symm

end StrictStability.Fold.Companion

