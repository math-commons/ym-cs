import LoopTimeHankel
/-!
# From a single receding test per word to the complete continuum decay criterion
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal
open History

def rowAt (G : Grid I) (l : ℕ) (z : I → ℤ) (v : TestWord) (j : I) :=
  row (G.beta j) l (G.loops j) (retime (G.symClock j) (witness v).word) (z j)

def bent (G : Grid I) (l : ℕ) (z : I → ℤ) (v : TestWord) (n : ℕ) (j : I) :=
  secondDifference (G.rowAt l z v j) n

def OpenAt (G : Grid I) (z : I → ℤ) (v : TestWord) (n : ℕ) (j : I) :=
  Window (G.box j) (retime (G.symClock j) (witness v).word) (z j) n

def Late (G : Grid I) (f : Filter I) (l : ℕ) (z : I → ℤ) (μ : ℝ) :=
  ∀ v : TestWord, ∃ B : ℝ, ∀ m : ℕ, ∃ᶠ j in f, ∃ n : ℕ,
    m ≤ n ∧ G.OpenAt z v n j ∧ G.bent l z v n j ≤ B * Real.exp (-μ)^n

def Seen (G : Grid I) (f : Filter I) (l : ℕ) (z : I → ℤ) :=
  ∃ (v : TestWord) (c : ℝ), 0 < c ∧ ∃ᶠ j in f, c ≤ G.bent l z v 2 j

lemma At.scale (h : G.At f z 1) (n : ℕ) : G.At f (fun j => n*z j) (n:ℝ) := by
  simpa only [At,Int.cast_mul,Int.cast_natCast,mul_left_comm _ (n:ℝ),mul_one]
    using (Tendsto.const_mul (n:ℝ) h)

lemma HasLimit.rowAt (a : G.HasLimit f l S) (h : G.At f z 1) (v : TestWord) (n : ℕ) :
    Tendsto (fun j => G.rowAt l z v j n) f (𝓝 (channel S v n)) := by
  rcases Nat.eq_zero_or_pos n with rfl|u
  · simp only [Grid.rowAt,row,Nat.cast_zero,zero_mul,channel,later_zero]
    exact a.rest (witness v)
  have p : G.At f (fun j => n*z j) ((n:ℝ≥0):ℝ) := by
    rw [NNReal.coe_natCast]
    exact h.scale n
  exact (Complex.continuous_re.tendsto _).comp
    (a.splice (witness v) (witness v) (s:=(n:ℝ≥0)) (by positivity) p)

lemma HasLimit.bent (a : G.HasLimit f l S) (h : G.At f z 1) (v : TestWord) (n : ℕ) :
    Tendsto (G.bent l z v n) f (𝓝 (bendAt S v n)) :=
  ((a.rowAt h v n).sub (a.rowAt h v (n+1))).sub
    ((a.rowAt h v (n+1)).sub (a.rowAt h v (n+2)))

theorem HasLimit.signal [f.NeBot] (a : G.HasLimit f l S) (h : G.At f z 1) :
    G.Seen f l z ↔ Signal S := by
  constructor
  · rintro ⟨v,c,p,d⟩
    exact ⟨v,p.trans_le (le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (a.bent h v 2) d)⟩
  rintro ⟨v,p⟩
  obtain ⟨c,u,d⟩ := exists_between p
  exact ⟨v,c,u,((a.bent h v 2).eventually_const_lt d).frequently.mono fun _ k => k.le⟩

theorem HasLimit.decay (a : G.HasLimit f l S) (h : G.At f z 1) {μ : ℝ}
    (u : G.Late f l z μ) :
    ∀ v, ∃ C, ∀ m, bendAt S v m ≤ C * Real.exp (-μ)^m := by
  intro v
  obtain ⟨B,b⟩ := u v
  refine ⟨max 4 B,fun m => ?_⟩
  apply le_of_tendsto_of_tendsto_of_frequently (a.bent h v m) tendsto_const_nhds
  refine ((b m).and_eventually (a.grows.even.and a.grows.thermal)).mono ?_
  rintro j ⟨⟨n,p,e,d⟩,w,y⟩
  exact late_comparison l _ w y e (Real.exp_pos _) d m p

end Grid

#print axioms Grid.At.scale
#print axioms Grid.HasLimit.rowAt
#print axioms Grid.HasLimit.bent
#print axioms Grid.HasLimit.signal
#print axioms Grid.HasLimit.decay

end YMCS.Torus.WilsonLoop.Time
