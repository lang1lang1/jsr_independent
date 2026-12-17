module

public import StrictStability.ReaderCenter
public import StrictStability.ReaderMarks

@[expose] public section

namespace StrictStability.Reader
open Fold

variable {d : ℕ} {B D : Type} {T : Table B D} {read : (Fin d → Bool) → Option (Phase × B)}
    {path : ℤ → RawEdge d} {layer : ℤ → Option ℕ}

/-- The first signs sampled from the two reference and data groups. -/
structure Samples (path : ℤ → RawEdge d) where
  X : ℤ → ℤ
  Y : ℤ → ℤ
  x : Signs
  y : Signs
  u : Fin d → Signs
  v : Fin d → Signs
  c : Center
  b : Center
  ax : Around x c
  ay : Around y b
  au : ∀ i, Paperfolding (u i)
  av : ∀ i, Paperfolding (v i)
  refX : ∀ n, hx (path n) = x (X n)
  refY : ∀ n, hy (path n) = y (Y n)
  dataX : ∀ n i, firstSign (path n) (.inr (.inl i)) = u i (X n)
  dataY : ∀ n i, firstSign (path n) (.inr (.inr i)) = v i (Y n)

namespace Samples

variable (s : Samples path)

def AtX (n : ℤ) (j : ℕ) := ∃ k, s.X n = point s.c j k

def AtY (n : ℤ) (j : ℕ) := ∃ k, s.Y n = point s.b j k

def DenseC : Prop := ∀ (j : ℕ) (k l : ℤ), ∃ n p q : ℤ, typeC (path n) ∧
  s.X n = point s.c j (k+2*p) ∧ s.Y n = point s.b j (l+2*q)

/-- Comparing the two data groups on type C edges forces a common code on every layer. -/
theorem codes (hd : s.DenseC) (legal : ∀ n, ∃ a, Allows T read (path n) a) :
    ∃ code : ℕ → Fin d → Bool, ∀ n j,
      (s.AtX n j → U (path n) = code j) ∧ (s.AtY n j → V (path n) = code j) := by
  have h (i : Fin d) : Coincide s.x (s.u i) s.y (s.v i) s.c s.b := by
    intro j k l
    obtain ⟨n, p, q, ht, hx', hy'⟩ := hd j k l
    obtain ⟨_, ha⟩ := legal n
    have he : U (path n) = V (path n) := by
      rcases ha.2.2 with ⟨ha, _⟩ | ⟨hb, _⟩ | ⟨_, he, _⟩
      · exact Bool.noConfusion (ha.2.symm.trans ht.1)
      · exact Bool.noConfusion (hb.2.symm.trans ht.2.1)
      · exact he
    exact ⟨p, q, by simpa only [U, V, s.refX, s.refY, s.dataX, s.dataY, hx', hy'] using congrFun he i⟩
  obtain ⟨code, hc⟩ := common_codes s.ax s.ay s.au s.av h
  refine ⟨code, fun n j => ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk⟩
    funext i
    simpa only [U, s.refX, s.dataX, hk] using congrFun (hc j k).1 i
  · rintro ⟨k, hk⟩
    funext i
    simpa only [V, s.refY, s.dataY, hk] using congrFun (hc j k).2 i

def tested (test : RawEdge d → Prop) (j k : ℕ) :=
  ∃ n, typeA (path n) ∧ s.AtX n j ∧ s.AtY n k ∧ test (path n)

/-- Coordinate and sign properties needed before the data tracks are decoded. -/
structure Geometry (layer : ℤ → Option ℕ) : Prop where
  dense : s.DenseC
  root : ∃ n, typeC (path n) ∧ (path n).1.1.1 = 2 ∧ s.AtX n 0
  cases : ∀ n j, layer n = some j →
    (typeA (path n) ∧ s.AtX n j) ∨ (typeB (path n) ∧ s.AtY n j) ∨ (typeC (path n) ∧ s.AtX n j)
  witnesses : Witnesses (s.tested neighborTest) (s.tested childTest)

theorem synchronize (h : s.Geometry layer) (legal : ∀ n, ∃ a, Allows T read (path n) a) :
    ∃ code, Synchronized path code layer := by
  obtain ⟨code, hc⟩ := s.codes h.dense legal
  have seen {test : RawEdge d → Prop} {j k : ℕ} (ht : s.tested test j k) : Seen path code test j k := by
    obtain ⟨n, ha, hx', hy', htest⟩ := ht
    exact ⟨n, ha, (hc n j).1 hx', (hc n k).2 hy', htest⟩
  refine ⟨code, ?_, ?_, ?_⟩
  · obtain ⟨n, ht, hp, hx'⟩ := h.root
    exact ⟨n, ht, hp, (hc n 0).1 hx'⟩
  · intro n j hj
    exact (h.cases n j hj).imp (And.imp_right (hc n j).1)
      (Or.imp (And.imp_right (hc n j).2) (And.imp_right (hc n j).1))
  · exact ⟨fun j => seen (h.witnesses.one j), fun j =>
      (h.witnesses.two_or_tail j).imp seen (fun ht k hk => seen (ht k hk)),
      fun j hj => seen (h.witnesses.even j hj), fun j => seen (h.witnesses.odd j)⟩

end Samples
end StrictStability.Reader
