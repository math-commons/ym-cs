import PulseTest
/-!
# Continuing a perturbation of just one temporal bond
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

def timed (t : Fin (n+1)) (z : ℂ) := if t = 0 then z else 0
def block (β : ℝ) (j : ℕ) (x : Base N) (z : ℂ) (b : Sample N) :=
  ∏ t, ∏ i, facePoly β j (Charge.spot e x (timed t z) b t i)

def perturbed (β : ℝ) (j k : ℕ) (x : Base N) (z : ℂ) (b : Sample N) :=
  block e β j x z b * frozen β j k (source e b) (stream e b)

lemma sep (p : 0 ≤ β) (j k : ℕ) (x : Base N) : Separated (perturbed e β j k x) := by
  have w : Continuous (fun b : Sample N => frozen β j k (source e b) (stream e b)) :=
    (frozen_cont (N:=N) (n:=n) p j k).comp (f:=fun b : Sample N => (source e b,stream e b)) ((source_cont e).prodMk (stream_cont e))
  have s (t : Fin (n+1)) (i : Plane.Edge N) :
      Separated (fun z b => facePoly β j (Charge.spot e x z b t i)) :=
    poly_sep _ _ (deformed_sep x i (h:=fun b => frame e b t) (v:=fun b => stream e b t)
      (A:=fun b => source e b t) (B:=fun b => source e b (finRotate _ t))
      ((continuous_apply t).comp (frame_cont e)) ((continuous_apply t).comp (stream_cont e))
      ((continuous_apply t).comp (source_cont e))
      ((continuous_apply (finRotate _ t)).comp (source_cont e)))
  have a (t : Fin (n+1)) (i : Plane.Edge N) :
      Separated (fun z b => facePoly β j (Charge.spot e x (timed t z) b t i)) := by
    by_cases h : t = 0
    · simpa only [timed,if_pos h] using s t i
    · simp only [timed,if_neg h]
      exact Separated.const ((s t i).cont 0)
  have y : Separated (block e β j x) :=
    Separated.prod (B:=fun t z b => ∏ i, facePoly β j (Charge.spot e x (timed t z) b t i))
      (fun t => Separated.prod (B:=fun i z b => facePoly β j (Charge.spot e x (timed t z) b t i)) (a t))
  exact y.mul (Separated.const w)

#print axioms sep

end Pulse
end YMCS.Torus.WilsonLoop.Time
