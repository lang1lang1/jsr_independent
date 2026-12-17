module

public import StrictStability.ReaderDrift

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {d : ℕ} {path : ℤ → RawEdge d}

def master (path : ℤ → RawEdge d) (n : ℤ) := (path n).1.2

def cumulative (path : ℤ → RawEdge d) (n : ℤ) := signZ (dst (path n)).2

theorem path_cumulative (h : Joins src dst path) : Cumulative (master path) (cumulative path) := by
  refine ⟨fun _ => signZ_sq _, fun n => ?_⟩
  unfold cumulative
  rw [h n]; exact signZ_mul _ _

theorem master_folds (h : Admissible src dst emit path) : Paperfolding (master path) := by
  obtain ⟨x,⟨p,hp⟩,hx⟩ := h.2 none
  have he (n : ℤ) : p n = n + p 0 := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => have hi := (hp n).1; simp [emit] at hi; omega
    | pred n ih => have hi := (hp (-↑n-1)).1; simp [emit] at hi; omega
  have hm : master path = fun n => x (n+p 0) := by
    funext n
    have hs := (hp n).2
    rw [he n] at hs
    simpa [emit,block,List.ofFn_succ,master] using (congrArg List.head? hs).symm
  rw [hm]; exact shift_fold hx _

def residual (F : ℤ → ℤ) (n : ℤ) := F n - 2*n

theorem path_axis (h : Joins src dst path) {F : ℤ → ℤ} (f : Choice → ℕ)
    (hf : ∀ n, F (n+1) = F n + f (path n).1)
    (he : ∀ a b : Choice, a.1.1+1+1 = b.1.1 →
      ((f a : ℤ) - 2) * signZ (target a).2 = ((f b : ℤ) - 2) * signZ (target b).2) :
    Axis (cumulative path) (residual F) := by
  intro n
  have hp (n : ℤ) : (path n).1.1.1 + 1 = (path (n+1)).1.1.1 := congrArg Prod.fst (h n)
  have hg := he (path (n+2)).1 (path n).1 (by
    rw [show n+2 = n+1+1 by omega, ← hp, ← hp]
    exact (by decide : ∀ p : Phase, p+1+1+1+1 = p) _)
  have hu (m : ℤ) : jump (cumulative path) (residual F) 0 m =
      ((f (path m).1 : ℤ) - 2) * signZ (target (path m).1).2 := by
    unfold jump residual cumulative dst
    rw [pow_zero,hf]; ring
  rw [hu,hu]; exact hg

theorem Cumulative.full {x : Signs} {a F : ℤ → ℤ} {c : Center} (ha : Cumulative x a)
    (h : Around x c) (hf : Axis a (residual F)) {j : ℕ} {n : ℤ} (hn : Aligned c (2*j) n) :
    (2:ℤ)^j ∣ F (n + 4^j) - F n := by
  have hd := ha.divisible h hf hn
  unfold residual at hd
  have he : (2:ℤ)^j ∣ 4^j := pow_dvd_pow_of_dvd (by decide) j
  rw [show F (n+4^j) - F n = F (n+4^j) - 2*(n+4^j) - (F n - 2*n) + 2*4^j by ring]
  exact dvd_add hd (dvd_mul_of_dvd_right he _)

/-- Both physical coordinates return to their old residues across each aligned block. -/
theorem path_divisible (h : Admissible src dst emit path) (s : Samples path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) :
    ∃ c, Around (master path) c ∧ ∀ j n, Aligned c (2*j) n →
      (2:ℤ)^j ∣ s.X (n+4^j) - s.X n ∧ (2:ℤ)^j ∣ s.Y (n+4^j) - s.Y n := by
  obtain ⟨c,hc⟩ := (around_iff _).mp (master_folds h)
  have ha := path_cumulative h.1
  have hx := path_axis h.1 deltaX hX (by decide)
  have hy := path_axis h.1 deltaY hY (by decide)
  exact ⟨c,hc,fun _ _ hn => ⟨ha.full hc hx hn,ha.full hc hy hn⟩⟩

end StrictStability.Reader

