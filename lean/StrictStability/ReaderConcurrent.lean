module

public import StrictStability.ReaderLines

@[expose] public section

namespace StrictStability.Reader

/-- Every simple intersection lies at the specified point. -/
def SimpleAt (p q : Bool → Center) (A B : Center) :=
  ∀ u v, Coherent u → Coherent v → ∀ i l,
    SameCenter (p i) (lineAt i u v) → SameCenter (q l) (lineAt l v u) →
    ¬ SameCenter (p (!i)) (lineAt (!i) u v) → ¬ SameCenter (q (!l)) (lineAt (!l) v u) →
    SameCenter A u ∧ SameCenter B v

variable {p q : Bool → Center} {A B a b : Center}

theorem SimpleAt.swap (h : SimpleAt p q A B) : SimpleAt q p B A :=
  fun u v hu hv i l hi hl hn hm => (h v u hv hu l i hl hi hm hn).symm

private theorem both {f : Bool → Prop} (i : Bool) (h : f i) (hn : f (!i)) : ∀ k, f k := by
  intro k; cases i <;> cases k <;> assumption

theorem SimpleAt.triple (h : SimpleAt p q A B) (hp : ∀ i, Coherent (p i))
    (hq : ∀ l, Coherent (q l)) (hb : Coherent b)
    (h₁ : ∀ i, SameCenter (p i) (lineAt i a b)) {l : Bool}
    (h₂ : SameCenter (q l) (lineAt l b a)) : SameCenter (q (!l)) (lineAt (!l) b a) := by
  by_contra hmiss
  have ho (i : Bool) : SameCenter (p i) (lineAt i A B) ∧ SameCenter (q (!l)) (lineAt (!l) B A) := by
    obtain ⟨u,v,hu,hv,hp',hq'⟩ := intersection (hp i) (hq (!l)) i (!l)
    have hnot (h₃ : SameCenter a u ∧ SameCenter b v) : False :=
      hmiss (hq'.trans (h₃.2.symm.line h₃.1.symm _))
    have hp'' : ¬ SameCenter (p (!i)) (lineAt (!i) u v) := by
      intro he
      have hall : ∀ i, SameCenter (p i) (lineAt i u v) := both i hp' he
      exact hnot (parallel_unique hb hv fun t => (h₁ t).symm.trans (hall t))
    have hq'' : ¬ SameCenter (q (!!l)) (lineAt (!!l) v u) := by
      rw [Bool.not_not]
      exact fun he => hnot (cross_unique ((h₁ i).symm.trans hp') (h₂.symm.trans he))
    obtain ⟨hA,hB⟩ := h u v hu hv i (!l) hp' hq' hp'' hq''
    exact ⟨hp'.trans (hA.symm.line hB.symm _),hq'.trans (hB.symm.line hA.symm _)⟩
  have hB : Coherent B := by
    obtain ⟨u,v,hu,hv,hp',hq'⟩ := intersection (hp false) (hq (!l)) false (!l)
    have hv' := (cross_unique ((ho false).1.symm.trans hp') ((ho false).2.symm.trans hq')).2
    intro j k hj
    have hd := (pow_dvd_pow (2:ℤ) hj).trans (hv'.symm k)
    convert dvd_add (dvd_add hd (hv hj)) (hv' j) using 1; ring
  obtain ⟨ha',hb'⟩ := parallel_unique hb hB fun i => (h₁ i).symm.trans (ho i).1
  exact hmiss ((ho false).2.trans (hb'.symm.line ha'.symm _))

/-- Either a triple intersection occurs, or all the cross intersections coincide. -/
theorem SimpleAt.concurrent (h : SimpleAt p q A B) (hp : ∀ i, Coherent (p i))
    (hq : ∀ l, Coherent (q l)) : ∃ u v,
      (∀ i, SameCenter (p i) (lineAt i u v)) ∧ ∀ l, SameCenter (q l) (lineAt l v u) := by
  by_contra hn
  have hall (i l : Bool) : SameCenter (p i) (lineAt i A B) ∧ SameCenter (q l) (lineAt l B A) := by
    obtain ⟨u,v,hu,hv,hp',hq'⟩ := intersection (hp i) (hq l) i l
    have hd : ¬ SameCenter (p (!i)) (lineAt (!i) u v) := by
      intro he
      have ht : ∀ i, SameCenter (p i) (lineAt i u v) := both i hp' he
      exact hn ⟨u,v,ht,both l hq' (h.triple hp hq hv ht hq')⟩
    have he : ¬ SameCenter (q (!l)) (lineAt (!l) v u) := by
      intro he
      have ht : ∀ l, SameCenter (q l) (lineAt l v u) := both l hq' he
      exact hd (h.swap.triple hq hp hu ht hp')
    obtain ⟨hA,hB⟩ := h u v hu hv i l hp' hq' hd he
    exact ⟨hp'.trans (hA.symm.line hB.symm _),hq'.trans (hB.symm.line hA.symm _)⟩
  exact hn ⟨A,B,fun i => (hall i false).1,fun l => (hall false l).2⟩

variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {c : Center}

theorem References.concurrent (r : References s) (h : Admissible src dst emit path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1)
    (ht : ∀ n, typeA (path n) ∨ typeB (path n) ∨ typeC (path n))
    (hc : Around (master path) c) :
    SameCenter r.pcenter (lineAt true s.c s.b) ∧ SameCenter r.qcenter (lineAt true s.b s.c) := by
  have hs : SimpleAt r.cp r.cq (origin s.X c) (origin s.Y c) :=
    fun u v hu hv _ _ => r.no_simple h hX hY ht hc hu hv
  obtain ⟨u,v,hp,hq⟩ := hs.concurrent (fun i _ _ hj => (r.aroundP i).residue hj)
    (fun i _ _ hj => (r.aroundQ i).residue hj)
  have hu : SameCenter s.c u := hp false
  have hv : SameCenter s.b v := hq false
  exact ⟨(hp true).trans (hu.symm.line hv.symm true),(hq true).trans (hv.symm.line hu.symm true)⟩

end StrictStability.Reader
