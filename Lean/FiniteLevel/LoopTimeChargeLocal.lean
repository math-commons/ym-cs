import LoopTimeChargePrior
/-!
# A separated compact-space integrand on the original links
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)
def spot (x : Base N) (z : ℂ) (b : Sample N) (t : Fin (n+1)) (i : Plane.Edge N) :=
  deformed x i z (frame e b t) (stream e b t) (source e b t) (source e b (finRotate _ t))

def interaction (β : ℝ) (j : ℕ) (x : Base N) (z : ℂ) (b : Sample N) :=
  ∏ t, ∏ i, facePoly β j (spot e x z b t i)

def localize (β : ℝ) (j k : ℕ) (f : Line N → ℂ) (x : Base N) (z : ℂ) (b : Sample N) :=
  f (loop e b) * (interaction e β j x z b * frozen β j k (source e b) (stream e b))

lemma localize_sep (p : 0 ≤ β) (j k : ℕ) {f : Line N → ℂ} (u : Continuous f)
    (x : Base N) : Separated (localize e β j k f x) := by
  have w : Continuous (fun b : Sample N => frozen β j k (source e b) (stream e b)) :=
    (frozen_cont (N:=N) (n:=n) p j k).comp (f:=fun b : Sample N => (source e b,stream e b)) ((source_cont e).prodMk (stream_cont e))
  have s (t : Fin (n+1)) (i : Plane.Edge N) :
      Separated (fun z b => facePoly β j (spot e x z b t i)) :=
    poly_sep _ _ (deformed_sep x i (h:=fun b => frame e b t) (v:=fun b => stream e b t)
      (A:=fun b => source e b t) (B:=fun b => source e b (finRotate _ t))
      ((continuous_apply t).comp (frame_cont e)) ((continuous_apply t).comp (stream_cont e))
      ((continuous_apply t).comp (source_cont e))
      ((continuous_apply (finRotate _ t)).comp (source_cont e)))
  have y : Separated (interaction e β j x) :=
    Separated.prod (B:=fun t z b => ∏ i, facePoly β j (spot e x z b t i))
      (fun t => Separated.prod (B:=fun i z b => facePoly β j (spot e x z b t i)) (s t))
  exact (Separated.const (u.comp (loop_cont e))).mul (y.mul (Separated.const w))

end Charge

#print axioms Charge.localize_sep

end YMCS.Torus.WilsonLoop.Time
