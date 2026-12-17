module

public import StrictStability.ReaderOrigin

@[expose] public section

namespace StrictStability.Reader
open Fold

/-- A coherent system of residues, with arbitrary integral representatives. -/
def Coherent (a : Center) := ∀ ⦃j k : ℕ⦄, j ≤ k → (2:ℤ)^j ∣ a k - a j

def Near (a : Center) (u : ℤ) (j : ℕ) := (2:ℤ)^j ∣ u-a j

def SameCenter (a b : Center) := ∀ j : ℕ, Near a (b j) j

variable {a b c : Center} {x : Signs} {u v : ℤ} {j k : ℕ}

theorem Near.down (h : Coherent a) (hk : j ≤ k) (hu : Near a u k) : Near a u j := by
  rw [Near,show u-a j = (u-a k)+(a k-a j) by omega]
  exact dvd_add ((pow_dvd_pow _ hk).trans hu) (h hk)

theorem Near.sub (hu : Near a u j) (hv : Near a v j) : (2:ℤ)^j ∣ u-v := by
  simpa using dvd_sub hu hv

theorem Near.move (hu : Near a u j) (hv : (2:ℤ)^j ∣ v-u) : Near a v j := by
  rw [Near,show v-a j = (v-u)+(u-a j) by omega]; exact dvd_add hv hu

theorem Near.change (hu : Near a u j) (he : SameCenter a b) : Near b u j := by
  exact hu.sub (he j)

theorem Around.constant_near (hx : Around x c) (ha : Coherent a) (hne : ¬ SameCenter c a) :
    ∃ j, ∀ u v, Near a u j → Near a v j → x u = x v := by
  unfold SameCenter at hne
  push Not at hne
  obtain ⟨j,hj⟩ := hne
  refine ⟨j+1,fun u v hu hv => hx.off_eq (k := j) ?_ (hu.sub hv)⟩
  intro he
  exact hj ((show Near c v j from he).move (by
    have hd := hv.down ha (Nat.le_succ _)
    rw [show a j-v = -(v-a j) by omega]; exact dvd_neg.mpr hd))

variable {d : ℕ} {path : ℤ → RawEdge d}

def InBox (s : Samples path) (a b : Center) (j : ℕ) (n : ℤ) :=
  Near a (s.X n) j ∧ Near b (s.Y n) j

/-- At a nonzero point the master sign is constant on a sufficiently small box
when the cumulative sign is fixed. Both choices of the latter are dense. -/
theorem master_constant (h : Admissible src dst emit path) (s : Samples path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1)
    (hc : Around (master path) c) (ha : Coherent a) (hb : Coherent b)
    (hne : ¬ (SameCenter (origin s.X c) a ∧ SameCenter (origin s.Y c) b)) :
    ∃ j, ∀ m n, InBox s a b j m → InBox s a b j n → cumulative path m = cumulative path n →
      master path m = master path n := by
  have he : ∃ j, ¬(Near (origin s.X c) (a j) j ∧ Near (origin s.Y c) (b j) j) := by
    by_contra! he; exact hne ⟨fun j => (he j).1, fun j => (he j).2⟩
  obtain ⟨j,hj⟩ := he
  refine ⟨j+1,fun m n hm hn heq => hc.off_eq (k := 2*j) ?_ ?_⟩
  · intro hn'
    rw [Aligned,pow_mul,show (2:ℤ)^2 = 4 by decide] at hn'
    obtain ⟨hx,hy⟩ := (origin_iff h s hX hY hc j n).mp hn'
    have ht := hn.1.down ha (Nat.le_succ _)
    have hu := hn.2.down hb (Nat.le_succ _)
    exact hj ⟨by simpa [Near] using dvd_sub hx ht,by simpa [Near] using dvd_sub hy hu⟩
  · have ht := (path_digits h s hX hY).recover _ m n heq (hm.1.sub hn.1) (hm.2.sub hn.2)
    have hd : (2:ℤ)^(2*j+1) ∣ 2^(2*(j+1)) := pow_dvd_pow _ (by omega)
    rw [pow_mul,show (2:ℤ)^2 = 4 by decide] at hd
    exact hd.trans ht

end StrictStability.Reader
