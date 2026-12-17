module

public import StrictStability.FoldInterval
public import StrictStability.Fold

@[expose] public section

/-! Descent for finite runs of good windows. -/

noncomputable section
namespace StrictStability.Fold.Loss

def Clean (x : Signs) (a : ℤ) (n : ℕ) : Prop := ∀ j, a < j → j+7 ≤ a+n → Good x j

def Sparse (x : Signs) (a : ℤ) (n : ℕ) : Prop :=
  ∀ j, a < j → j+3 ≤ a+n → ¬(hit x j ∧ hit x (j+1))

theorem clean_parity {x : Signs} {a : ℤ} {n : ℕ} (hg : Clean x a n) (hn : 8 ≤ n) :
    ∃ r : ℤ, (r = a ∨ r = a+1) ∧ ∀ i, a < i → i+2 ≤ a+n → hit x i → i%2 = r%2 := by
  obtain ⟨u, _, hu, hu', _, _, hlu, _, _, hpu⟩ := hg (a+1) (by omega) (by omega)
  have hpar (j : ℤ) (hj : a < j) (hj' : j+7 ≤ a+n) :
      ∀ i, j ≤ i → i < j+6 → hit x i → i%2 = u%2 := by
    have hj₁ : a+1 ≤ j := by omega
    clear hj
    induction j using Int.inductionOn' (b := a+1) with
    | zero =>
      intro i hi hi' hhit
      exact (hpu i hi hi' hhit).symm
    | succ j hj ih =>
      obtain ⟨v, _, hv, hv', _, _, hlv, _, _, hpv⟩ := hg (j+1) (by omega) hj'
      have hvu : v%2 = u%2 := by
        by_cases he : v < j+6
        · exact ih (by omega) hj v (by omega) he hlv
        obtain ⟨w, _, hw, hw', _, _, hlw, _, _, hpw⟩ := hg j (by omega) (by omega)
        have hwu := ih (by omega) hj w hw hw' hlw
        by_cases hw' : w = j
        · omega
        · exact (hpv w (by omega) (by omega) hlw).trans hwu
      exact fun i hi hi' hhit => (hpv i hi hi' hhit).symm.trans hvu
    | pred j hj ih => omega
  let r := a + (u-a)%2
  refine ⟨r, by unfold r; omega, fun i hi hi' hhit => ?_⟩
  let j := min i (a+n-7)
  have h := hpar j (by unfold j; omega) (by unfold j; omega) i (by unfold j; omega)
    (by unfold j; omega) hhit
  unfold r
  omega

theorem clean_descent {x : Signs} {a : ℤ} {n : ℕ} (hg : Clean x a n) (hn : 8 ≤ n) :
    ∃ (l r m : ℕ), l ≤ 1 ∧ r ≤ 1 ∧ n = 2*m+1+l+r ∧
      Sparse (retained x (a+l)) 0 m ∧
      ∀ {K : Type} [NormedField K] (f : Form K) (s : K),
      read f (s^2) x (a+l) (2*m+1) = read f.bar ((s^2)^2) (retained x (a+l)) 0 m := by
  obtain ⟨b,hb,hp⟩ := clean_parity hg hn
  let l := (b-a).toNat
  let m := (n-l-1)/2
  let r := n-l-(2*m+1)
  have hl : l ≤ 1 := by unfold l; omega
  have hr : r ≤ 1 := by unfold r m; omega
  have hlen : n = 2*m+1+l+r := by unfold r m; omega
  have hbl : a+l = b := by unfold l; omega
  refine ⟨l,r,m,hl,hr,hlen,?_⟩
  rw [hbl]
  constructor
  · rintro j hj hj' ⟨h₁,h₂⟩
    let k := b+2*j
    have hkg := hg (k-1) (by unfold k; omega) (by unfold k; omega)
    have hk : hit x k ↔ hit x (k+2) := by
      unfold hit retained k at *
      rw [show b+2*(j+2) = b+2*j+2+2 by omega] at h₁
      rw [← h₁, eq_comm]
    have he : hit x (k+2) ↔ hit x (k+4) := by
      unfold hit retained k at *
      rw [show b+2*(j+1) = b+2*j+2 by omega, show b+2*(j+1+2) = b+2*j+4+2 by omega] at h₂
      rw [show b+2*j+2+2 = b+2*j+4 by omega, ← h₂, eq_comm]
    obtain ⟨i, t, hi, hi', ht, ht', hu, hv, hit', _⟩ := hkg
    have hui := hp i (by unfold k at *; omega) (by unfold k at *; omega) hu
    have hm (z : ℤ) (hz : k-1 ≤ z) (hz' : z < k-1+6) (heq : z%2 = b%2) : hit x z ↔ hit x k := by
      have : z = k ∨ z = k+2 ∨ z = k+4 := by unfold k at *; omega
      rcases this with rfl | rfl | rfl
      · rfl
      · exact hk.symm
      · exact (hk.trans he).symm
    exact hv ((hm t ht ht' (by omega)).mpr ((hm i hi hi' hui).mp hu))
  · intro K _ f s
    let y : Signs := fun i => if (i-b)%2 = 0 then x i else if (i-b)%4 = 1 then x (b+1) else !(x (b+1))
    have hy : Alternates y b := by
      intro i
      unfold hit y
      split_ifs <;> first | omega | simp
    have hret : retained y b = retained x b := by
      funext i
      simp [retained, y]
    have heq (i : ℕ) (hi : i ≤ 2*m+1) : x (b+i) = y (b+i) := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases he : i%2 = 0
        · simp [y, show (i:ℤ)%2 = 0 by omega]
        by_cases h1 : i = 1
        · subst i; simp [y]
        have hprev := ih (i-2) (by omega) (by omega)
        have hx : ¬hit x (b+↑(i-2 : ℕ)) := fun h => by have := hp _ (by omega) (by omega) h; omega
        have hy' := hy (↑i/2-1)
        unfold hit at hx hy'
        rw [show b+2*(↑i/2-1)+1 = b+↑(i-2 : ℕ) by omega] at hy'
        rw [show b+↑(i-2 : ℕ)+2 = b+i by omega] at hx hy'
        exact (show ∀ a b c d : Bool, a = b → a ≠ c → b ≠ d → c = d by decide) _ _ _ _ hprev hx hy'
    have hprod : f.Tprod s (letters x b) (2*m+1) = f.Tprod s (letters y b) (2*m+1) := by
      unfold Form.Tprod
      congr 2
      apply List.map_congr_left
      intro j hj
      unfold letters
      rw [heq _ (List.mem_range.mp hj)]
    have hdec := read_decimate f (s^2) hy 0 m
    rw [hret, mul_zero, add_zero] at hdec
    refine Eq.trans ?_ hdec
    rw [read, read, ← Form.Tprod_entry _ _ (sq_letters x b), ← Form.Tprod_entry _ _ (sq_letters y b), hprod]

end StrictStability.Fold.Loss
