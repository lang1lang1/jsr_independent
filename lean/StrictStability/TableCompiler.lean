module

public import StrictStability.TableUniformSearch
public import StrictStability.TableUniversal

@[expose] public section

/-! Number the states of a universal table paired with a finite countdown.
The only input to the construction is the index of a forbidden-prefix program. -/

namespace StrictStability.Table
open Nat.Partrec (Code)
open scoped Classical

namespace Compiler

variable {X B D : Type}

private def square (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i,j)

private theorem square_prim : Primrec square :=
  Primrec.list_flatMap .list_range (Primrec.list_map (Primrec.list_range.comp .fst)
    ((Primrec.snd.comp .fst).pair .snd))

private noncomputable def rows (x : X) (l : List X) (R : X → X → Prop) :=
  (square l.length).filter fun p => decide (R (l.getD p.1 x) (l.getD p.2 x))

private theorem rows_prim [Primcodable X] (x : X) {R : X → X → Prop} (h : PrimrecRel R) :
    Primrec fun l => rows x l R := by
  have hp : PrimrecRel fun (p : ℕ × ℕ) (l : List X) => R (l.getD p.1 x) (l.getD p.2 x) :=
    h.comp ((Primrec.list_getD x).comp .snd (Primrec.fst.comp .fst))
      ((Primrec.list_getD x).comp .snd (Primrec.snd.comp .fst))
  exact hp.listFilter.comp (square_prim.comp .list_length) .id

private theorem mem_rows (x : X) (l : List X) (R : X → X → Prop)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    (i,j) ∈ rows x l R ↔ R (l.getD i x) (l.getD j x) := by
  have h : (i,j) ∈ square l.length := List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  simp [rows,h]

private noncomputable def tabulate (x : X) (l : List X) (T : Table X D) : Description D :=
  ((List.range l.length).filter fun i => decide (T.root (l.getD i x)),
    rows x l T.next, rows x l T.left, rows x l T.right, l.map T.output)

private theorem tabulate_iff (x : X) (l : List X) (T : Table X D) (a : ℕ → D) :
    (tabulate x l T).table.Produces a ↔
      ∃ z : ℕ → X, (∀ j, z j ∈ l) ∧ T.Solution z ∧ ∀ j, T.output (z j) = a j := by
  let U := (tabulate x l T).table
  let I := Fin (l.map T.output).length
  let read : I → X := fun i => l.getD i.val x
  have bound (i : I) : i.val < l.length := by simpa using i.isLt
  have out (i : I) : U.output i = T.output (read i) := by
    change (l.map T.output).get i = T.output (l.getD i.val x)
    rw [List.getD_eq_getElem _ _ (bound i), List.get_eq_getElem, List.getElem_map]
  have sol (y : ℕ → I) : U.Solution y ↔ T.Solution (fun j => read (y j)) := by
    have hr : U.root (y 0) ↔ T.root (read (y 0)) := by
      change (y 0).val ∈ (List.range l.length).filter (fun i => decide (T.root (l.getD i x))) ↔ _
      simp [bound,read]
    refine and_congr hr (forall_congr' fun j => ?_)
    exact and_congr (mem_rows x l T.next (bound (y j)) (bound (y (j+1))))
      (and_congr (mem_rows x l T.left (bound (y j)) (bound (y (2*j))))
        (mem_rows x l T.right (bound (y j)) (bound (y (2*j+1)))))
  constructor
  · rintro ⟨y,hy,ha⟩
    refine ⟨fun j => read (y j),fun j => ?_,(sol y).mp hy,fun j => (out _).symm.trans (ha j)⟩
    dsimp only [read]
    rw [List.getD_eq_getElem _ _ (bound (y j))]
    exact List.getElem_mem (bound (y j))
  rintro ⟨z,hm,hz,ha⟩
  have pick (j : ℕ) : ∃ i : I, read i = z j := by
    obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp (hm j)
    refine ⟨⟨k,by simpa using hk⟩,?_⟩
    exact (List.getD_eq_getElem l x hk).trans h
  choose y hy using pick
  refine ⟨y,(sol y).mpr ?_,fun j => (out (y j)).trans ?_⟩
  · rw [show (fun j => read (y j)) = z from funext hy]
    exact hz
  · rw [hy,ha]

private theorem tabulate_prim [Primcodable X] [Primcodable D] (x : X) (l : ℕ → List X)
    (hl : Primrec l) (root : X → ℕ → Prop) (hr : PrimrecRel root)
    (N L R : X → X → Prop) (hn : PrimrecRel N) (hu : PrimrecRel L)
    (hv : PrimrecRel R) (out : X → D) (ho : Primrec out) :
    Primrec fun e => tabulate x (l e) ⟨fun s => root s e,N,L,R,out⟩ := by
  have hp : PrimrecRel fun (i e : ℕ) => root ((l e).getD i x) e :=
    hr.comp ((Primrec.list_getD x).comp (hl.comp .snd) .fst) .snd
  exact (hp.listFilter.comp (Primrec.list_range.comp (Primrec.list_length.comp hl)) .id).pair
    (((rows_prim x hn).comp hl).pair (((rows_prim x hu).comp hl).pair
      (((rows_prim x hv).comp hl).pair (Primrec.list_map hl (ho.comp .snd)))))

private def states (alphabet : List B) (e : ℕ) : List (ℕ × B) :=
  (List.range (e+1)).flatMap fun k => alphabet.map fun b => (k,b)

private theorem states_prim [Primcodable B] (alphabet : List B) : Primrec (states alphabet) :=
  Primrec.list_flatMap (Primrec.list_range.comp .succ)
    (Primrec.list_map (.const alphabet) ((Primrec.snd.comp .fst).pair .snd))

private def countdown (T : Table B (Bool × D)) (e : ℕ) : Table (ℕ × B) D where
  root s := s.1 = e ∧ T.root s.2
  next s t := t.1 = s.1 - 1 ∧ (T.output s.2).1 = decide (s.1 = 0) ∧ T.next s.2 t.2
  left s t := T.left s.2 t.2
  right s t := T.right s.2 t.2
  output s := (T.output s.2).2

private theorem specialize_iff (T : Table B (Bool × D)) (b : B) (alphabet : List B)
    (hall : ∀ u, u ∈ alphabet) (e : ℕ) (a : ℕ → D) :
    (tabulate (0,b) (states alphabet e) (countdown T e)).table.Produces a ↔
      T.Produces (fun j => (decide (e ≤ j),a j)) := by
  rw [tabulate_iff]
  constructor
  · rintro ⟨z,_,⟨hr,ht⟩,ha⟩
    have count (j : ℕ) : (z j).1 = e - j := by
      induction j with
      | zero => exact hr.1
      | succ j ih => rw [(ht j).1.1,ih,Nat.sub_sub]
    refine ⟨fun j => (z j).2,⟨hr.2,fun j => ⟨(ht j).1.2.2,(ht j).2⟩⟩,fun j => ?_⟩
    exact Prod.ext (by simpa only [count,Nat.sub_eq_zero_iff_le] using (ht j).1.2.1) (ha j)
  rintro ⟨z,⟨hr,ht⟩,ha⟩
  refine ⟨fun j => (e-j,z j),fun j => ?_,⟨⟨rfl,hr⟩,fun j => ?_⟩,fun j => congrArg Prod.snd (ha j)⟩
  · exact List.mem_flatMap.mpr ⟨e-j,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨z j,hall _,rfl⟩⟩
  · refine ⟨⟨(Nat.sub_sub e j 1).symm,?_,(ht j).1⟩,(ht j).2⟩
    change (T.output (z j)).1 = decide (e-j = 0)
    simp [ha,Nat.sub_eq_zero_iff_le]

private theorem finite_pred [Primcodable X] [Finite X] (p : X → Prop) : PrimrecPred p :=
  (Primrec.dom_finite fun x => decide (p x)).primrecPred

private theorem specialize_prim [Primcodable B] [Finite B] [Primcodable D]
    (T : Table B (Bool × D)) (b : B) (alphabet : List B) :
    Primrec fun e => tabulate (0,b) (states alphabet e) (countdown T e) := by
  have root : PrimrecRel fun (s : ℕ × B) (e : ℕ) => s.1 = e ∧ T.root s.2 :=
    (Primrec.eq.comp (Primrec.fst.comp .fst) .snd).and
      ((finite_pred T.root).comp (Primrec.snd.comp .fst))
  have edge (R : B → B → Prop) : PrimrecRel fun (s t : ℕ × B) => R s.2 t.2 :=
    (finite_pred (fun p : B × B => R p.1 p.2)).comp
      ((Primrec.snd.comp .fst).pair (Primrec.snd.comp .snd))
  have hn : PrimrecRel (countdown T 0).next := by
    have test : Primrec fun s : ℕ × B => decide (s.1 = 0) :=
      (Primrec.eq.comp .fst (.const 0)).decide
    exact (Primrec.eq.comp (Primrec.fst.comp .snd)
      (Primrec.nat_sub.comp (Primrec.fst.comp .fst) (.const 1))).and
      ((Primrec.eq.comp ((Primrec.dom_finite fun u => (T.output u).1).comp (Primrec.snd.comp .fst))
        (test.comp .fst)).and (edge T.next))
  exact tabulate_prim (0,b) _ (states_prim alphabet) _ root _ _ _ hn (edge T.left) (edge T.right)
    _ ((Primrec.dom_finite fun u => (T.output u).2).comp .snd)

/-- Specialize the first output track of a fixed table to the unary cut at `e`. -/
theorem specialize_track [Finite B] [Primcodable D] (T : Table B (Bool × D)) :
    ∃ f : ℕ → Description D, Primrec f ∧
      ∀ e a, (f e).table.Produces a ↔ T.Produces (fun j => (decide (e ≤ j),a j)) := by
  cases isEmpty_or_nonempty B with
  | inl h =>
    let empty : Description D := ([],[],[],[],[])
    refine ⟨fun _ => empty,.const _,fun _ _ => ⟨?_,?_⟩⟩
    · rintro ⟨z,_⟩
      exact Fin.elim0 (z 0)
    · rintro ⟨z,_⟩
      exact isEmptyElim (z 0)
  | inr h =>
    obtain ⟨b⟩ := h
    let _ := Fintype.ofFinite B
    let _ := Primcodable.ofEquiv _ (Fintype.equivFin B)
    let alphabet : List B := Finset.univ.toList
    exact ⟨_,specialize_prim T b alphabet,specialize_iff T b alphabet (by simp [alphabet])⟩

end Compiler

/-- For a fixed finite output alphabet, a primitive recursive function writes
the root list, the three relation lists and the output list from a program index.
The table excludes exactly the cylinders whose prefixes the program accepts. -/
theorem compile_prefix {D : Type} [Primcodable D] [Finite D] (blank : D) :
    ∃ compile : ℕ → Description D, Primrec compile ∧
      ∀ (e : ℕ) (a : ℕ → D), (compile e).table.Produces a ↔
        ∀ n, ¬ ((Denumerable.ofNat Code e).eval
          (Encodable.encode (List.ofFn fun i : Fin n => a i))).Dom := by
  obtain ⟨B,hB,T,hT⟩ := universal_prefix blank
  obtain ⟨f,hf,hs⟩ := Compiler.specialize_track T
  exact ⟨f,hf,fun e a => (hs e a).trans (hT e a)⟩

end StrictStability.Table
