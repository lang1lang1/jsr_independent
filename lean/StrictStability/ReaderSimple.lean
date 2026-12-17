module

public import StrictStability.ReaderCrossing

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {a b c : Center}

namespace References

variable (r : References s)

def xp (i : Bool) := if i then r.xy else s.x
def yp (i : Bool) := if i then r.yx else s.y
def cp (i : Bool) := if i then r.pcenter else s.c
def cq (i : Bool) := if i then r.qcenter else s.b

theorem aroundP (i : Bool) : Around (r.xp i) (r.cp i) := by
  cases i; exact s.ax; exact r.ap

theorem aroundQ (i : Bool) : Around (r.yp i) (r.cq i) := by
  cases i; exact s.ay; exact r.aq

def P (i : Bool) (n : ℤ) := r.xp i (line i (s.X n) (s.Y n))
def Q (i : Bool) (n : ℤ) := r.yp i (line i (s.Y n) (s.X n))

theorem prodP (i : Bool) (n : ℤ) : p (path n) = mulSign (r.P i n) (r.P (!i) n) := by
  rw [p,s.refX,r.refP]; cases i
  · rfl
  · exact (by decide : ∀ a b, mulSign a b = mulSign b a) _ _

theorem prodQ (i : Bool) (n : ℤ) : q (path n) = mulSign (r.Q i n) (r.Q (!i) n) := by
  rw [q,s.refY,r.refQ]; cases i
  · rfl
  · exact (by decide : ∀ a b, mulSign a b = mulSign b a) _ _

theorem no_simple (h : Admissible src dst emit path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1)
    (ht : ∀ n, typeA (path n) ∨ typeB (path n) ∨ typeC (path n))
    (hc : Around (master path) c) (ha : Coherent a) (hb : Coherent b)
    {i l : Bool} (hp : SameCenter (r.cp i) (lineAt i a b))
    (hq : SameCenter (r.cq l) (lineAt l b a))
    (hpn : ¬ SameCenter (r.cp (!i)) (lineAt (!i) a b))
    (hqn : ¬ SameCenter (r.cq (!l)) (lineAt (!l) b a)) :
    SameCenter (origin s.X c) a ∧ SameCenter (origin s.Y c) b := by
  by_contra he
  obtain ⟨j,hj⟩ := master_constant h s hX hY hc ha hb he
  obtain ⟨k,hk⟩ := (r.aroundP (!i)).constant_near (line_coherent ha hb _) hpn
  obtain ⟨m,hm⟩ := (r.aroundQ (!l)).constant_near (line_coherent hb ha _) hqn
  let N := j+k+m
  have hs := crossing_signs (path_digits h s hX hY) ha hb (r.aroundP i) (r.aroundQ l) hp hq N
  obtain ⟨u,hu,hsu,_,_⟩ := hs true true true
  obtain ⟨v,hv,hsv,hp',hq'⟩ := hs (mulSign (!(master path u)) (r.P (!i) u))
    (mulSign (master path u) (r.Q (!l) u)) true
  have down (n : ℤ) (hn : InBox s a b N n) (t : ℕ) (hle : t ≤ N) : InBox s a b t n :=
    ⟨hn.1.down ha hle,hn.2.down hb hle⟩
  have heq := hj u v (down u hu _ (by unfold N; omega)) (down v hv _ (by unfold N; omega))
    (hsu.trans hsv.symm)
  have hpk := down u hu k (by unfold N; omega)
  have hpl := down v hv k (by unfold N; omega)
  have hqk := down u hu m (by unfold N; omega)
  have hql := down v hv m (by unfold N; omega)
  have hpv : r.P (!i) u = r.P (!i) v := hk _ _ (hpk.1.line hpk.2 _) (hpl.1.line hpl.2 _)
  have hqv : r.Q (!l) u = r.Q (!l) v := hm _ _ (hqk.2.line hqk.1 _) (hql.2.line hql.1 _)
  change r.P i v = _ at hp'
  change r.Q l v = _ at hq'
  have hcancel : ∀ a b, mulSign (mulSign a b) b = a := by decide
  have he₁ : p (path v) = !(master path v) := by rw [r.prodP i,hp',hpv,hcancel,heq]
  have he₂ : q (path v) = master path v := by rw [r.prodQ l,hq',hqv,hcancel,heq]
  have hlegal := ht v
  unfold typeA typeB typeC at hlegal
  unfold master at he₁ he₂
  cases hx : (path v).1.2 <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    Bool.true_eq_false, and_false, false_and, true_and, or_false]

end References
end StrictStability.Reader

