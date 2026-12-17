module

public import StrictStability.Machine
public import StrictStability.TableBlocks

@[expose] public section

/-! Fixed-width binary coding of effectively closed sets over finite alphabets. -/

namespace StrictStability.Table
namespace Blocks

variable {m : ℕ} {D : Type} (dec : (Fin m → Bool) → D)

def decode (w : List Bool) : List D :=
  (List.range (w.length/m)).map fun j => dec (fun i => w.getD (m*j+i) false)

theorem decode_prim [Primcodable D] : Primrec (decode dec) := by
  have hf : Primrec fun p : List Bool × ℕ => fun i : Fin m => p.1.getD (m*p.2+i) false := by
    apply Primrec.fin_curry.mpr
    exact (Primrec.list_getD false).comp (Primrec.fst.comp .fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const m) (Primrec.snd.comp .fst))
        (Primrec.fin_val.comp .snd))
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_div.comp .list_length (.const m)))
    ((Primrec.dom_finite dec).comp hf)

theorem decode_prefix (hm : 0 < m) (b : ℕ → Bool) (n : ℕ) :
    decode dec (List.ofFn fun i : Fin n => b i) =
      List.ofFn fun j : Fin (n/m) => dec (group m b j) := by
  unfold decode
  apply List.ext_getElem
  · simp
  intro i hi hi'
  have hi₀ : i < n/m := by simpa using hi'
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  congr 1
  funext j
  have hj : m*i+j.val < n := by
    have hh := (Nat.le_div_iff_mul_le hm).mp hi₀
    rw [Nat.succ_mul, mul_comm i m] at hh
    omega
  simp [List.getD, hj, group]

theorem good_iff (hm : 0 < m) (bad : List D → Prop) (b : ℕ → Bool) :
    (∀ n, ¬ bad (decode dec (List.ofFn fun i : Fin n => b i))) ↔
    ∀ n, ¬ bad (List.ofFn fun i : Fin n => dec (group m b i)) := by
  simp only [decode_prefix dec hm]
  constructor
  · intro h n
    simpa [Nat.mul_div_cancel _ hm] using h (n*m)
  · exact fun h n => h _

end Blocks

namespace Tape
open Blocks

/-- Every effectively closed set on a nonempty finite alphabet is the projection
of a finite table. The binary compiler reads only complete blocks of the code. -/
theorem realize {D : Type} [Primcodable D] [Finite D] (blank : D) {bad : List D → Prop} (hb : REPred bad) :
    ∃ (B : Type) (_ : Finite B) (T : Table B D),
      ∀ a, T.Produces a ↔ ∀ l, ¬ bad (List.ofFn fun i : Fin l => a i) := by
  classical
  let _ : Nonempty D := ⟨blank⟩
  let _ := Fintype.ofFinite D
  let m := Fintype.card D
  have hm : 0 < m := Fintype.card_pos
  let enc (d : D) (i : Fin m) := decide (Fintype.equivFin D d = i)
  have hinj : Function.Injective enc := by
    intro x y h
    have he := congrFun h (Fintype.equivFin D y)
    simpa [enc] using he
  let dec := Function.invFun enc
  have hdec : Function.LeftInverse dec enc := Function.leftInverse_invFun hinj
  have hre : REPred (fun w => bad (decode dec w)) := Partrec.comp hb (decode_prim dec).to_comp
  obtain ⟨B,hB,T,hT⟩ := realize_of_compiler compiler_bool false hre
  refine ⟨Fin m → B,inferInstance,combine T hm dec,fun a => ?_⟩
  constructor
  · rintro ⟨z,hz,ha⟩
    let b := fun i => T.output (spread hm z i)
    have ht := (good_iff dec hm bad b).mp ((hT b).mp ⟨_,spread_solution T hm dec hz,fun _ => rfl⟩)
    have ha' (n : ℕ) : dec (group m b n) = a n := by
      have he : group m b n = fun i => T.output (z n i) := by funext i; simp [group,b,spread_at]
      rw [he]; exact ha n
    simpa only [ha'] using ht
  · intro h
    let b := spread hm (fun i => enc (a i))
    have he (i : ℕ) : dec (group m b i) = a i := by
      have hh : group m b i = enc (a i) := by funext j; simp [group,b,spread_at]
      rw [hh,hdec _]
    obtain ⟨z,hz,ha⟩ := (hT b).mpr ((good_iff dec hm bad b).mpr (by simpa only [he] using h))
    refine ⟨_,group_solution T hm dec hz,fun i => ?_⟩
    change dec (fun j => T.output (z (m*i+j.val))) = a i
    simp only [ha]; exact he i

end Tape
end StrictStability.Table
