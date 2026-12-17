module

public import StrictStability.ReaderDigits

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {c : Center} {x : Signs} {a F : ℤ → ℤ}

def paired (c : Center) (j : ℕ) := c (2*j)

theorem Around.paired_compatible (h : Around x c) : Compatible (paired c) := by
  intro n
  have he := h.residue (show 2*n ≤ 2*(n+1) by omega)
  rwa [pow_mul,show (2:ℤ)^2 = 4 by decide] at he

def origin (F : ℤ → ℤ) (c : Center) (j : ℕ) := F (paired c j)

theorem Cumulative.at_origin (ha : Cumulative x a) (h : Around x c) (hf : Axis a (residual F))
    {j : ℕ} {n : ℤ} (hn : Aligned c (2*j) n) : (2:ℤ)^j ∣ F n-origin F c j := by
  apply blocks_congr (c := c) (k := 2*j) _ hn (show Aligned c (2*j) (paired c j) by simp [Aligned,paired])
  intro m hm
  rw [pow_mul,show (2:ℤ)^2 = 4 by decide]
  exact ha.full h hf hm

theorem Cumulative.origin_compatible (ha : Cumulative x a) (h : Around x c)
    (hf : Axis a (residual F)) {k j : ℕ} (hle : j ≤ k) :
    (2:ℤ)^j ∣ origin F c k-origin F c j := by
  apply ha.at_origin h hf
  exact h.residue (by omega : 2*j ≤ 2*k)

variable {d : ℕ} {path : ℤ → RawEdge d}

/-- The master valuation is twice the smaller coordinate valuation, up to the low bit. -/
theorem origin_iff (h : Admissible src dst emit path) (s : Samples path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1)
    (hc : Around (master path) c) (j : ℕ) (n : ℤ) :
    (4:ℤ)^j ∣ n-paired c j ↔
      (2:ℤ)^j ∣ s.X n-origin s.X c j ∧ (2:ℤ)^j ∣ s.Y n-origin s.Y c j := by
  have ha := path_cumulative h.1
  have hx := path_axis h.1 deltaX hX (by decide)
  have hy := path_axis h.1 deltaY hY (by decide)
  have he (m : ℤ) : (4:ℤ)^j ∣ m-paired c j ↔ Aligned c (2*j) m := by
    rw [Aligned,pow_mul,show (2:ℤ)^2 = 4 by decide]; rfl
  constructor
  · intro hn
    exact ⟨ha.at_origin hc hx ((he n).mp hn),ha.at_origin hc hy ((he n).mp hn)⟩
  rintro ⟨h₁,h₂⟩
  obtain ⟨m,hm,heq⟩ := ha.both_signs hc (2*j) (paired c j) (dst (path n)).2
  have hm' : Aligned c (2*j) m := hm
  have hd := (path_digits h s hX hY).recover j m n heq
    (by simpa using dvd_sub (ha.at_origin hc hx hm') h₁)
    (by simpa using dvd_sub (ha.at_origin hc hy hm') h₂)
  simpa using dvd_sub ((he m).mpr hm') hd

end StrictStability.Reader
