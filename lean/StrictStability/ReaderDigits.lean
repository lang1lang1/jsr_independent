module

public import StrictStability.ReaderRecovery
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {d : ℕ} {path : ℤ → RawEdge d}

/-- Independent finite digits of the two coordinates, with either cumulative sign. -/
structure Digits (s : Samples path) : Prop where
  recover : ∀ j n m, cumulative path n = cumulative path m →
    (2:ℤ)^j ∣ s.X n-s.X m → (2:ℤ)^j ∣ s.Y n-s.Y m → (4:ℤ)^j ∣ n-m
  choose : ∀ (j : ℕ) (u v : ℤ) (b : Bool), ∃ n,
    cumulative path n = signZ b ∧ (2:ℤ)^j ∣ s.X n-u ∧ (2:ℤ)^j ∣ s.Y n-v

private def digit (j : ℕ) (n : ℤ) : Fin (2^j) :=
  ⟨(n%2^j).toNat,by
    have hp : (0:ℤ) < 2^j := by positivity
    have he := Int.emod_lt_of_pos n hp
    exact_mod_cast (show ((n%2^j).toNat:ℤ) < 2^j by omega)⟩

private theorem digit_eq (j : ℕ) (n m : ℤ) : digit j n = digit j m ↔ (2:ℤ)^j ∣ m-n := by
  have hp : (0:ℤ) < 2^j := by positivity
  have hn := Int.emod_nonneg n hp.ne'
  have hm := Int.emod_nonneg m hp.ne'
  rw [← Int.modEq_iff_dvd,Int.ModEq,Fin.ext_iff]
  simp only [digit]; omega

private theorem digit_surj (s : Samples path) (b : Bool) (j : ℕ)
    (hr : ∀ n m, cumulative path n = cumulative path m →
      (2:ℤ)^j ∣ s.X n-s.X m → (2:ℤ)^j ∣ s.Y n-s.Y m → (4:ℤ)^j ∣ n-m)
    (hs : ∀ r : ℤ, ∃ n, (4:ℤ)^j ∣ n-r ∧ cumulative path n = signZ b) :
    ∀ u v : ℤ, ∃ n, cumulative path n = signZ b ∧ (2:ℤ)^j ∣ s.X n-u ∧ (2:ℤ)^j ∣ s.Y n-v := by
  choose t ht hb using hs
  let f : Fin (4^j) → Fin (2^j) × Fin (2^j) := fun r =>
    (digit j (s.X (t r)),digit j (s.Y (t r)))
  have hi : Function.Injective f := by
    intro r q he
    have hx := (digit_eq j _ _).mp (congrArg Prod.fst he)
    have hy := (digit_eq j _ _).mp (congrArg Prod.snd he)
    have hd := hr _ _ ((hb _).trans (hb _).symm) hx hy
    have hh : (4:ℤ)^j ∣ (q.val : ℤ)-r.val := by
      convert dvd_sub hd (dvd_sub (ht q.val) (ht r.val)) using 1; ring
    have hl (i : Fin (4^j)) : (i.val:ℤ) < 4^j := by exact_mod_cast i.isLt
    rw [← Int.modEq_iff_dvd,Int.ModEq,Int.emod_eq_of_lt (by omega) (hl r),
      Int.emod_eq_of_lt (by omega) (hl q)] at hh
    exact Fin.ext (by omega)
  have hc : Fintype.card (Fin (4^j)) = Fintype.card (Fin (2^j) × Fin (2^j)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← mul_pow]; rfl
  intro u v
  obtain ⟨r,hr⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).2 (digit j u,digit j v)
  exact ⟨_, hb r, (digit_eq _ _ _).mp (congrArg Prod.fst hr.symm),
    (digit_eq _ _ _).mp (congrArg Prod.snd hr.symm)⟩

theorem path_digits (h : Admissible src dst emit path) (s : Samples path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1) : Digits s := by
  obtain ⟨c,hc⟩ := (around_iff _).mp (master_folds h)
  have ha := path_cumulative h.1
  have hx := path_axis h.1 deltaX hX (by decide)
  have hy := path_axis h.1 deltaY hY (by decide)
  have hb : Basis c (cumulative path) (residual s.X) (residual s.Y) := fun j n hn =>
    ha.rows hc hx hy (start_rows h.1 s hX hY) j n (hn.lower hc (Nat.le_succ _))
  have hr (j : ℕ) (n m : ℤ) (he : cumulative path n = cumulative path m) :=
    recover_physical ha hc hx hy hb he j
  refine ⟨hr,fun j u v b => digit_surj s b j (hr j) (fun r => ?_) u v⟩
  simpa only [pow_mul,show (2:ℤ)^2 = 4 by decide] using ha.both_signs hc (2*j) r b

end StrictStability.Reader
