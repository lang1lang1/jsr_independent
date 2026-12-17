module

public import StrictStability.Structural

@[expose] public section

/-! Primitive recursive signed fractions for the two clock parameters. -/
noncomputable section
namespace StrictStability.Universal

def Effective (f : ℕ → ℝ) : Prop := ∃ p n d : ℕ → ℕ, Primrec p ∧ Primrec n ∧ Primrec d ∧
  ∀ i, 0 < d i ∧ f i = ((p i:ℝ)-n i)/d i

namespace Effective
variable {f g : ℕ → ℝ}

theorem const (q : ℚ) : Effective (fun _ => (q:ℝ)) := by
  refine ⟨_,_,_,.const q.num.toNat,.const (-q.num).toNat,.const q.den,fun i => ⟨q.den_pos,?_⟩⟩
  have he : (q.num.toNat : ℝ) - ((-q.num).toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  rw [he]; norm_cast; simp

theorem of_rational {x : ℝ} (h : ∃ q : ℚ, (q:ℝ) = x) : Effective (fun _ => x) := by
  obtain ⟨q,rfl⟩ := h; exact const q

theorem add (hf : Effective f) (hg : Effective g) : Effective fun i => f i + g i := by
  obtain ⟨p,n,d,hp,hn,hd,h⟩ := hf
  obtain ⟨a,b,c,ha,hb,hc,k⟩ := hg
  refine ⟨_,_,_,Primrec.nat_add.comp (Primrec.nat_mul.comp hp hc) (Primrec.nat_mul.comp ha hd),
    Primrec.nat_add.comp (Primrec.nat_mul.comp hn hc) (Primrec.nat_mul.comp hb hd),
    Primrec.nat_mul.comp hd hc,fun i => ?_⟩
  obtain ⟨hd',hf⟩ := h i
  obtain ⟨hc',hg⟩ := k i
  refine ⟨Nat.mul_pos hd' hc',?_⟩
  dsimp only; rw [hf,hg]; push_cast; field_simp; ring

theorem neg (hf : Effective f) : Effective fun i => -f i := by
  obtain ⟨p,n,d,hp,hn,hd,h⟩ := hf
  refine ⟨n,p,d,hn,hp,hd,fun i => ⟨(h i).1,?_⟩⟩
  dsimp only; rw [(h i).2,← neg_div,neg_sub]

theorem sub (hf : Effective f) (hg : Effective g) : Effective fun i => f i - g i := hf.add hg.neg

theorem mul (hf : Effective f) (hg : Effective g) : Effective fun i => f i * g i := by
  obtain ⟨p,n,d,hp,hn,hd,h⟩ := hf
  obtain ⟨a,b,c,ha,hb,hc,k⟩ := hg
  refine ⟨_,_,_,Primrec.nat_add.comp (Primrec.nat_mul.comp hp ha) (Primrec.nat_mul.comp hn hb),
    Primrec.nat_add.comp (Primrec.nat_mul.comp hn ha) (Primrec.nat_mul.comp hp hb),
    Primrec.nat_mul.comp hd hc,fun i => ⟨Nat.mul_pos (h i).1 (k i).1,?_⟩⟩
  dsimp only; rw [(h i).2,(k i).2]; push_cast; rw [div_mul_div_comm]; congr 1; ring

theorem sum {α : Type} (s : Finset α) {F : ℕ → α → ℝ} (h : ∀ a, Effective fun i => F i a) :
    Effective fun i => ∑ a ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem encode (hf : Effective f) : ∃ r : ℕ → Fraction, Primrec r ∧
    ∀ i, 0 < (r i).2.2 ∧ (value (r i) : ℝ) = f i := by
  obtain ⟨p,n,d,hp,hn,hd,h⟩ := hf
  refine ⟨fun i => fraction (p i) (n i) (d i), Primrec.ite (Primrec.nat_le.comp hn hp)
    ((Primrec.const false).pair ((Primrec.nat_sub.comp hp hn).pair hd))
    ((Primrec.const true).pair ((Primrec.nat_sub.comp hn hp).pair hd)),fun i => ?_⟩
  simp only [fraction_den,value_fraction,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast]
  exact ⟨(h i).1,(h i).2.symm⟩

end Effective

def select (e : ℕ) : ℝ := (parameter (e+1) : ℝ)

theorem select_eq (e : ℕ) : select e = (1/2:ℝ)^(4^(e+1) : ℕ) := by simp [select,parameter]

theorem select_range (e : ℕ) : 0 < select e ∧ select e ≤ 1/2 := by
  obtain ⟨h₁,h₂⟩ := parameter_range (e+1)
  exact ⟨Rat.cast_pos.mpr h₁, by simpa [select] using (Rat.cast_le (K := ℝ)).mpr h₂⟩

theorem effective_select : Effective select := by
  refine ⟨_,_,_,.const 1,.const 0,(fixed_pow_primrec 2).comp ((fixed_pow_primrec 4).comp Primrec.succ),
    fun e => ⟨by positivity,?_⟩⟩
  simp [select,parameter]

end StrictStability.Universal
