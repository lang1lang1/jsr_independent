module

public import StrictStability.FoldGermTrace
public import StrictStability.FoldAnalyticCut

@[expose] public section

/-! Assembly of the finite-interval polynomial from the last-letter increments. -/

noncomputable section
namespace StrictStability.Fold.Loss

def windowJet (pos : Bool) (x : Signs) (a : ℤ) (n : ℕ) : Jet :=
  ⟨second pos (forward x (a+1)) n, coeff3 pos (forward x (a+1)) n,
   coeff4 pos (forward x (a+1)) n⟩

private def plus (A B : Jet) : Jet := ⟨A.q+B.q,A.u+B.u,A.v+B.v⟩

private def partialJet (I : ℕ → Jet) : ℕ → Jet
  | 0 => ⟨0,0,0⟩
  | n+1 => plus (partialJet I n) (I n)

private theorem step_expands {L M : ℝ → ℝ} {A B : Jet}
    (hl : Expands L A) (hm : Expands (fun s => M s - L s) B) : Expands M (plus A B) := by
  obtain ⟨C,hC,hc⟩ := hl
  obtain ⟨D,hD,hd⟩ := hm
  refine ⟨C+D,by positivity,fun s hs => ?_⟩
  have he : remainder M (plus A B) s = remainder L A s + remainder (fun t => M t-L t) B s := by
    simp only [remainder,plus,Jet.eval]; ring
  rw [he,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hc s hs) (hd s hs))

private theorem short_bounds {A : Jet} {s : ℝ} (hs : Small s)
    (h : |A.q| ≤ 2^56 ∧ |A.u| ≤ 2^56 ∧ |A.v| ≤ 2^56) :
    -2^70 ≤ A.eval s ∧ -(2^60*s^3) ≤ A.high s := by
  obtain ⟨hq,hu,hv⟩ := h
  have hs₀ := hs.1
  have hs₁ : s ≤ 1 := by linarith [hs.2]
  have hq' := mul_le_mul_of_nonneg_right (abs_le.mp hq).1 (sq_nonneg s)
  have hu' := mul_le_mul_of_nonneg_right (abs_le.mp hu).1 (by positivity : 0 ≤ s^3)
  have hv' := mul_le_mul_of_nonneg_right (abs_le.mp hv).1 (by positivity : 0 ≤ s^4)
  rw [Jet.eval,Jet.high]
  constructor
  · linarith [pow_le_one₀ hs₀.le hs₁ (n := 2),pow_le_one₀ hs₀.le hs₁ (n := 3),pow_le_one₀ hs₀.le hs₁ (n := 4)]
  · linarith [pow_le_pow_of_le_one hs₀.le hs₁ (by decide : 3 ≤ 4),show 0 < s^3 by positivity]

private theorem assembled_bounds {pos : Bool} {x : Signs} {a : ℤ} {s : ℝ} (hs : Small s)
    (J : ℕ → Jet)
    (hshort : ∀ n, n ≤ 7 → |(J n).q| ≤ 2^56 ∧ |(J n).u| ≤ 2^56 ∧ |(J n).v| ≤ 2^56)
    (hstep : ∀ n, J (n+8) = plus (J (n+7)) (windowJet pos x a n)) (n : ℕ) :
    layer pos s x a n - 2^70 ≤ (J n).eval s ∧ higher pos s x a n - 2^60*s^3 ≤ (J n).high s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 7
    · simpa [layer,higher,Nat.sub_eq_zero_of_le hn] using short_bounds hs (hshort n hn)
    let m := n-8
    have he : n = m+8 := by unfold m; omega
    obtain ⟨hl,hh⟩ := ih (m+7) (by omega)
    rw [he,hstep]
    simp only [layer,higher,show m+8-7 = m+1 by omega, Nat.add_sub_cancel, Finset.sum_range_succ,
      Jet.eval,Jet.high,plus,windowJet,P,polynomial] at hl hh ⊢
    constructor <;> linarith

theorem assemble {pos : Bool} {f : Form ℂ} {p : ℕ} (hp : p ≤ 4)
    (hshort : ∀ j x a n, n < 7 → ∃ J,
      Expands (fun s => losses f p j s x a (n+1) - losses f p j s x a n) J)
    (hlong : ∀ j x a n, Expands
      (fun s => losses f p j s x a (n+8) - losses f p j s x a (n+7)) (windowJet pos x a n)) :
    ∃ J, Expansion pos (losses f p) J := by
  choose I hI using hshort
  let step : Jets := fun j x a n => if h : n < 7 then I j x a n h else windowJet pos x a (n-7)
  let J : Jets := fun j x a => partialJet (step j x a)
  have hinc (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ) :
      Expands (fun s => losses f p j s x a (n+1) - losses f p j s x a n) (step j x a n) := by
    unfold step
    split
    · exact hI _ _ _ _ ‹_›
    · have h := hlong j x a (n-7)
      rwa [show n-7+8 = n+1 by omega, show n-7+7 = n by omega] at h
  have ha (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ) : Expands (fun s => losses f p j s x a n) (J j x a n) := by
    induction n with
    | zero => exact ⟨0,le_rfl,fun s _ => by simp [J,partialJet,remainder,Jet.eval,losses,weight]⟩
    | succ n ih => exact step_expands ih (hinc j x a n)
  have hstep (j : ℕ) (x : Signs) (a : ℤ) (n : ℕ) :
      J j x a (n+8) = plus (J j x a (n+7)) (windowJet pos x a n) := by
    change plus (J j x a (n+7)) (step j x a (n+7)) = _
    simp [step]
  refine ⟨J,ha,analytic_cut hp ha,?_,?_⟩
  · intro j s hs x a n
    exact (assembled_bounds hs (J j x a) (jet_short_bound hp ha j x a) (hstep j x a) n).1
  · intro j s hs x a n
    exact (assembled_bounds hs (J j x a) (jet_short_bound hp ha j x a) (hstep j x a) n).2

end StrictStability.Fold.Loss
