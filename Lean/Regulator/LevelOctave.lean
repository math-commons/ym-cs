import LevelExtend
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

def twice (L : Period) : Period := fun i => 2*L i

def Octave (f h : Period → ℝ) :=
  ∀ L ∈ sizes, 8*(f L - h L) = f (twice L) - h (twice L)

lemma DoubleTest.octave (e : DoubleTest f h U V W) (a : Traces f) (b : Traces h)
    (u : Determines U) (v : Determines V) (w : Determines W) : Octave f h := by
  have eq (t x y) (r : 0 < t) (p : 0 < x) (q : 0 < y) :
      8*(f (cell t x y) - h (cell t x y)) =
        f (cell (2*t) (2*x) (2*y)) - h (cell (2*t) (2*x) (2*y)) := by
    have r' : 0 < 2*t := by positivity
    have p' : 0 < 2*x := by positivity
    have q' : 0 < 2*y := by positivity
    have i := e.extend a b u v w r p q
    have j := e.extend a b u v w q r' p
    have k := e.extend a b u v w p q' r'
    unfold SameDefect at i j k
    rw [← a.2.2 _ _ _ r' p q,← b.2.2 _ _ _ r' p q] at j
    rw [← a.2.2 _ _ _ q' r' p,← b.2.2 _ _ _ q' r' p,
      a.2.2 _ _ _ p' q' r',b.2.2 _ _ _ p' q' r'] at k
    linarith only [i,j,k]
  intro L l
  have z := eq _ _ _ (l 2) (l 0) (l 1)
  rwa [show cell (L 2) (L 0) (L 1) = L by funext i; fin_cases i <;> rfl,
    show cell (2*L 2) (2*L 0) (2*L 1) = twice L by funext i; fin_cases i <;> rfl] at z

end
end YMCS.Torus.ObservationGrid
