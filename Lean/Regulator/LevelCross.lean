import LevelCurve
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

/-- Equality of the logarithmic double-cover defects. -/
def SameDefect (f h : Period → ℝ) (L N : Period) :=
  2 * (f L - h L) = f N - h N

lemma Determines.cross {A B : ℝ → Period} (u : Determines U)
    (a : Curve (f ∘ A)) (b : Curve (h ∘ A)) (c : Curve (f ∘ B)) (d : Curve (h ∘ B))
    (e : ∀ z ∈ U, SameDefect f h (A z) (B z)) (p : 0 < t) :
    SameDefect f h (A t) (B t) := by
  have q (z) (j : z ∈ U) :
      f (A z) + f (A z) + h (B z) = h (A z) + h (A z) + f (B z) := by
    have := e z j
    unfold SameDefect at this
    linarith
  have k := u.curve ((a.add a).add d) ((b.add b).add c) q p
  simp only [Function.comp_apply] at k
  unfold SameDefect
  linarith

lemma SameDefect.turn {x' y' t' : ℝ} (u : SameDefect f h (cell t x y) (cell t' x' y'))
    (a : Traces f) (b : Traces h) (r : 0 < t) (p : 0 < x) (q : 0 < y)
    (r' : 0 < t') (p' : 0 < x') (q' : 0 < y') :
    SameDefect f h (cell y t x) (cell y' t' x') := by
  unfold SameDefect at *
  rwa [a.2.2 t x y r p q,b.2.2 t x y r p q,a.2.2 t' x' y' r' p' q',
    b.2.2 t' x' y' r' p' q'] at u

end
end YMCS.Torus.ObservationGrid
