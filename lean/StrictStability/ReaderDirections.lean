module

public import StrictStability.ReaderSpots

@[expose] public section

namespace StrictStability.Reader

variable {d : ℕ} {path : ℤ → RawEdge d} {s : Samples path} {c : Center}

theorem Digits.spots (hd : Digits s) (j k : ℕ) (t u : ℤ) (z : Bool) :
    ∃ n, Spot s.c j t (s.X n) ∧ Spot s.b k u (s.Y n) ∧ cumulative path n = signZ z := by
  obtain ⟨n,hn,hx,hy⟩ := hd.choose (j+k+2) (s.c (j+2)+2^j*(2*t+1)) (s.b (k+2)+2^k*(2*u+1)) z
  exact ⟨n,(pow_dvd_pow _ (by omega)).trans hx,(pow_dvd_pow _ (by omega)).trans hy,hn⟩

namespace References

variable (r : References s)

def Through : Prop := SameCenter r.pcenter (lineAt true s.c s.b) ∧
  SameCenter r.qcenter (lineAt true s.b s.c)

def ep (j : ℕ) := mulSign (dir s.x s.c j 0) (dir r.xy (lineAt true s.c s.b) j 0)
def eq' (j : ℕ) := mulSign (dir s.y s.b j 0) (dir r.yx (lineAt true s.b s.c) j 0)

variable {r}

theorem horizontal (hr : r.Through) (hd : Digits s) (j : ℕ) (b z : Bool) :
    ∃ n, InBox s s.c s.b j n ∧ cumulative path n = signZ z ∧ p (path n) = r.ep j ∧ q (path n) = b := by
  let q' := dir r.yx (lineAt true s.b s.c) (j+1) 0
  obtain ⟨t,ht⟩ := dir_choose s.ay (.refl _) (j+3) (mulSign b q')
  obtain ⟨n,hx,hy,hn⟩ := hd.spots j (j+3) 0 t z
  have ha : Coherent s.c := fun _ _ h => s.ax.residue h
  have hb : Coherent s.b := fun _ _ h => s.ay.residue h
  have hv := hy.near hb
  refine ⟨n,⟨hx.near ha,hv.down hb (by omega)⟩,hn,?_,?_⟩
  · rw [p,s.refX,r.refP,hx.read s.ax (.refl _),(hx.along (hv.down hb (by omega)) hb).read r.ap hr.1]
    rfl
  · rw [q,s.refY,r.refQ,hy.read s.ay (.refl _),(hx.transverse hv ha).read r.aq hr.2,ht]
    exact (by decide : ∀ a b, mulSign (mulSign a b) b = a) _ _

theorem vertical (hr : r.Through) (hd : Digits s) (j : ℕ) (b z : Bool) :
    ∃ n, InBox s s.c s.b j n ∧ cumulative path n = signZ z ∧ p (path n) = b ∧ q (path n) = r.eq' j := by
  let p' := dir r.xy (lineAt true s.c s.b) (j+1) 0
  obtain ⟨t,ht⟩ := dir_choose s.ax (.refl _) (j+3) (mulSign b p')
  obtain ⟨n,hx,hy,hn⟩ := hd.spots (j+3) j t 0 z
  have ha : Coherent s.c := fun _ _ h => s.ax.residue h
  have hb : Coherent s.b := fun _ _ h => s.ay.residue h
  have hu := hx.near ha
  refine ⟨n,⟨hu.down ha (by omega),hy.near hb⟩,hn,?_,?_⟩
  · rw [p,s.refX,r.refP,hx.read s.ax (.refl _),(hy.transverse hu hb).read r.ap hr.1,ht]
    exact (by decide : ∀ a b, mulSign (mulSign a b) b = a) _ _
  · rw [q,s.refY,r.refQ,hy.read s.ay (.refl _),(hy.along (hu.down ha (by omega)) ha).read r.aq hr.2]
    rfl

theorem diagonal (hr : r.Through) (hd : Digits s) (j : ℕ) (z : Bool) :
    ∃ n, InBox s s.c s.b j n ∧ cumulative path n = signZ z ∧
      p (path n) = !(r.ep j) ∧ q (path n) = !(r.eq' j) := by
  obtain ⟨n,hx,hy,hn⟩ := hd.spots j j 0 0 z
  refine ⟨n,⟨hx.near (fun _ _ h => s.ax.residue h),hy.near (fun _ _ h => s.ay.residue h)⟩,hn,?_,?_⟩
  · rw [p,s.refX,r.refP,hx.read s.ax (.refl _),(hx.diagonal hy).read r.ap hr.1,dir_flip r.ap hr.1]
    exact (by decide : ∀ a b, mulSign a (!b) = !(mulSign a b)) _ _
  · rw [q,s.refY,r.refQ,hy.read s.ay (.refl _),(hy.diagonal hx).read r.aq hr.2,dir_flip r.aq hr.2]
    exact (by decide : ∀ a b, mulSign a (!b) = !(mulSign a b)) _ _

private theorem sign_rule {e : RawEdge d} (h : typeA e ∨ typeB e ∨ typeC e) :
    (p e = true ∧ q e = false → e.1.2 = true) ∧ (p e = false ∧ q e = true → e.1.2 = false) := by
  unfold typeA typeB typeC at h; grind

/-- The common intersection is exactly the canonical origin of the two coordinates. -/
theorem at_origin (r : References s) (h : Admissible src dst emit path)
    (hX : ∀ n, s.X (n+1) = s.X n + deltaX (path n).1)
    (hY : ∀ n, s.Y (n+1) = s.Y n + deltaY (path n).1)
    (ht : ∀ n, typeA (path n) ∨ typeB (path n) ∨ typeC (path n))
    (hc : Around (master path) c) :
    SameCenter (origin s.X c) s.c ∧ SameCenter (origin s.Y c) s.b := by
  by_contra hne
  have hr : r.Through := r.concurrent h hX hY ht hc
  have hd := path_digits h s hX hY
  obtain ⟨j,hj⟩ := master_constant h s hX hY hc (fun _ _ h => s.ax.residue h)
    (fun _ _ h => s.ay.residue h) hne
  obtain ⟨n,hn,hs,hp,hq⟩ := horizontal hr hd j (!(r.ep j)) true
  obtain ⟨m,hm,ht',hp',hq'⟩ := vertical hr hd j (!(r.eq' j)) true
  obtain ⟨k,hk,hk',hpk,hqk⟩ := diagonal hr hd j true
  have hm' := hj n m hn hm (hs.trans ht'.symm)
  have hl := hj n k hn hk (hs.trans hk'.symm)
  have h1 := sign_rule (ht n)
  have h2 := sign_rule (ht m)
  have h3 := sign_rule (ht k)
  unfold master at hm' hl
  cases he : r.ep j <;> cases hf : r.eq' j <;>
    simp only [hp,hq,hp',hq',hpk,hqk,he,hf,Bool.not_true,Bool.not_false] at h1 h2 h3 <;> grind

end References
end StrictStability.Reader
