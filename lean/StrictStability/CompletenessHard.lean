module

public import StrictStability.Reduction

@[expose] public section

/-! A single padded interpreter for reductions into every small rational interval. -/

namespace StrictStability
open Nat.Partrec

/-- The two natural numbers represent the numerator and the exponent of the denominator. -/
abbrev Dyadic := ℕ × ℕ

def dyadicValue (x : Dyadic) : ℚ := x.1 / (2 : ℚ)^x.2

/-- The first coordinate of the outer pair is free padding. -/
def diverges (n : ℕ) : Prop :=
  let p := (n.pred.unpair.2).unpair
  ¬ (Code.eval (Denumerable.ofNat Code p.1) p.2).Dom

theorem diverges_complement_re : REPred fun n => ¬ diverges n := by
  have hp := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.pred))
  have h := (Code.eval_part.comp ((Primrec.ofNat Code).comp (Primrec.fst.comp hp)).to_comp
    (Primrec.snd.comp hp).to_comp).dom_re
  exact h.of_eq fun n => by simp [diverges]

def pad (l : ℕ) (c : Code) (x : ℕ) := Nat.pair l (Nat.pair (Encodable.encode c) x) + 1

theorem pad_primrec (l : ℕ) (c : Code) : Primrec (pad l c) :=
  Primrec.succ.comp (Primrec₂.natPair.comp (.const l)
    (Primrec₂.natPair.comp (.const (Encodable.encode c)) .id))

theorem pad_eval (l : ℕ) (c : Code) (x : ℕ) : diverges (pad l c x) ↔ ¬ (c.eval x).Dom := by
  simp [diverges, pad]

theorem code_for_re {p : ℕ → Prop} (hp : REPred p) : ∃ c : Code, ∀ x, p x ↔ (c.eval x).Dom := by
  unfold REPred at hp
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (hp.map (Computable.const 0).to₂))
  exact ⟨c, fun x => by rw [hc]; simp [Part.dom_iff_mem]⟩

theorem small_parameters {δ : ℚ} (hδ : 0 < δ) : ∃ L : ℕ, ∀ n ≥ L, parameter n ≤ δ := by
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / δ)
  refine ⟨L, fun n hn => ?_⟩
  have he : L ≤ (2 : ℕ)^(4^n : ℕ) := hn.trans ((Nat.lt_pow_self (by decide : 1 < (4 : ℕ))).le.trans
    Nat.lt_two_pow_self.le)
  have hb : 1 / δ ≤ (2 : ℚ)^(4^n : ℕ) := hL.le.trans (by exact_mod_cast he)
  unfold parameter
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ hδ).mp hb

variable {d : ℕ} (A B C : Square d ℚ)

def StableOn (δ : ℚ) (x : Dyadic) : Prop :=
  0 < dyadicValue x ∧ dyadicValue x ≤ δ ∧ radius (pencil ![A,B] ![0,C] (dyadicValue x)) < 1

theorem stable_pad (h : Realizes A B C diverges) (l : ℕ) (c : Code) (x : ℕ) :
    radius (pencil ![A,B] ![0,C] (parameter (pad l c x))) < 1 ↔ (c.eval x).Dom := by
  obtain ⟨hp, hq⟩ := parameter_range (pad l c x)
  obtain ⟨hle, he⟩ := h _ hp hq
  have hh : (∃ n : ℕ, 0 < n ∧ diverges n ∧ parameter (pad l c x) = parameter n) ↔
      diverges (pad l c x) := by
    constructor
    · rintro ⟨n, _, hn, hn'⟩
      rwa [parameter_injective hn']
    · exact fun hx => ⟨_, Nat.succ_pos _, hx, rfl⟩
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, he, hh, pad_eval, not_not]

/-- Each map outputs a legal input, even when the source predicate is false. -/
theorem hard_on_interval (h : Realizes A B C diverges) {δ : ℚ} (hδ : 0 < δ)
    (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Dyadic, Primrec f ∧ (∀ x, 0 < dyadicValue (f x) ∧ dyadicValue (f x) ≤ δ) ∧
      ∀ x, p x ↔ StableOn A B C δ (f x) := by
  obtain ⟨c, hc⟩ := code_for_re hp
  obtain ⟨l, hl⟩ := small_parameters hδ
  let f : ℕ → Dyadic := fun x => (1, 4 ^ pad l c x)
  have he (x) : dyadicValue (f x) = parameter (pad l c x) := by simp [f, dyadicValue, parameter]
  have hv (x) : 0 < dyadicValue (f x) ∧ dyadicValue (f x) ≤ δ := by
    rw [he]
    exact ⟨(parameter_range _).1, hl _ ((Nat.left_le_pair _ _).trans (Nat.le_succ _))⟩
  refine ⟨f, (Primrec.const 1).pair ((fixed_pow_primrec 4).comp (pad_primrec l c)), hv, fun x => ?_⟩
  rw [StableOn, and_iff_right (hv x).1, and_iff_right (hv x).2, he, stable_pad A B C h, hc]

end StrictStability

