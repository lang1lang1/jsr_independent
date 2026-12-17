module

public import StrictStability.ReaderSimple

@[expose] public section

namespace StrictStability.Reader

variable {a b c e : Center}

theorem SameCenter.refl (a : Center) : SameCenter a a := by intro j; simp [Near]

theorem SameCenter.symm (h : SameCenter a b) : SameCenter b a := by
  intro j; rw [Near,← neg_sub]; exact dvd_neg.mpr (h j)

theorem SameCenter.trans (h : SameCenter a b) (he : SameCenter b c) : SameCenter a c :=
  fun j => (h j).move (he j)

theorem SameCenter.line (ha : SameCenter a c) (hb : SameCenter b e) (i : Bool) :
    SameCenter (lineAt i a b) (lineAt i c e) := fun j => (ha j).line (hb j) i

private theorem inv3 (j : ℕ) (x : ℤ) : (2:ℤ)^j ∣ 3*(-third j*x)-x := by
  have ht := third_formula j
  have hd : (2:ℤ)^j ∣ 4^j := pow_dvd_pow_of_dvd (by decide) j
  convert dvd_mul_of_dvd_left hd (-x) using 1
  linear_combination -x*ht

private theorem cancel3 {j : ℕ} {x : ℤ} (h : (2:ℤ)^j ∣ 3*x) : (2:ℤ)^j ∣ x := by
  convert dvd_sub (dvd_mul_of_dvd_right h (-third j)) (inv3 j x) using 1; ring

private theorem minus_coherent (ha : Coherent a) (hb : Coherent b) :
    Coherent (fun j => a j - 2*b j) := by
  intro j k hj
  rw [sub_sub_sub_comm,← mul_sub]; exact dvd_sub (ha hj) (dvd_mul_of_dvd_right (hb hj) _)

private theorem div_coherent (ha : Coherent a) : Coherent (fun j => -third j*a j) := by
  intro j k hj
  apply cancel3
  have hk := (pow_dvd_pow (2:ℤ) hj).trans (inv3 k (a k))
  convert dvd_add (dvd_sub hk (inv3 j (a j))) (ha hj) using 1; ring

/-- Cross normals have odd determinant, so each pair has a simultaneous solution. -/
theorem intersection (ha : Coherent a) (hb : Coherent b) (i l : Bool) :
    ∃ u v, Coherent u ∧ Coherent v ∧ SameCenter a (lineAt i u v) ∧ SameCenter b (lineAt l v u) := by
  cases i <;> cases l
  · exact ⟨a,b,ha,hb,.refl a,.refl b⟩
  · refine ⟨a,_,ha,minus_coherent hb ha,.refl a,fun j => ?_⟩
    simp [Near,lineAt,line]
  · refine ⟨_,b,minus_coherent ha hb,hb,fun j => ?_,.refl b⟩
    simp [Near,lineAt,line]
  · let u := fun j => third j*(b j-2*a j)
    have hu : Coherent u := by
      intro j k hj
      convert dvd_neg.mpr (div_coherent (minus_coherent hb ha) hj) using 1
      unfold u; ring
    refine ⟨_,u,minus_coherent ha hu,hu,fun j => ?_,fun j => ?_⟩
    · simp [Near,lineAt,line]
    · simp only [Near,lineAt,line,↓reduceIte,u]
      convert inv3 j (b j-2*a j) using 1
      ring

/-- Even the two normals belonging to the same pair determine a unique point. -/
theorem parallel_unique (hb : Coherent b) (he : Coherent e)
    (h : ∀ i, SameCenter (lineAt i a b) (lineAt i c e)) : SameCenter a c ∧ SameCenter b e := by
  refine ⟨h false,fun j => ?_⟩
  have hx : (2:ℤ)^(j+1) ∣ c (j+1)-a (j+1) := h false (j+1)
  have hy : (2:ℤ)^(j+1) ∣ c (j+1)+2*e (j+1)-(a (j+1)+2*b (j+1)) := h true (j+1)
  have hd : (2:ℤ)*2^j ∣ 2*(e (j+1)-b (j+1)) := by
    rw [← pow_succ']; convert dvd_sub hy hx using 1; ring
  have hl := (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hd
  have hd' : Near b (e (j+1)) j := (show Near b (b (j+1)) j from hb (Nat.le_succ _)).move hl
  simpa [Near] using dvd_sub hd' (he (Nat.le_succ j))


theorem cross_unique {i l : Bool} (hp : SameCenter (lineAt i a b) (lineAt i c e))
    (hq : SameCenter (lineAt l b a) (lineAt l e c)) : SameCenter a c ∧ SameCenter b e := by
  have he (j : ℕ) : (2:ℤ)^j ∣ c j-a j ∧ (2:ℤ)^j ∣ e j-b j := by
    obtain ⟨p,hp'⟩ := hp j
    obtain ⟨q,hq'⟩ := hq j
    cases i <;> cases l <;> simp only [lineAt,line,Bool.false_eq_true,↓reduceIte] at hp' hq'
    · exact ⟨⟨p,hp'⟩,⟨q,hq'⟩⟩
    · exact ⟨⟨p,hp'⟩,⟨q-2*p,by linear_combination hq'-2*hp'⟩⟩
    · exact ⟨⟨p-2*q,by linear_combination hp'-2*hq'⟩,⟨q,hq'⟩⟩
    · exact ⟨cancel3 ⟨2*q-p,by linear_combination 2*hq'-hp'⟩,
        cancel3 ⟨2*p-q,by linear_combination 2*hp'-hq'⟩⟩
  exact ⟨fun j => (he j).1,fun j => (he j).2⟩

end StrictStability.Reader
