import LoopTimeChargeBound
/-!
# The physical twisted density as a pointwise regulator limit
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

def twisted (β : ℝ) (k : ℕ) (f : Line N → ℂ) (x : Base N) (z : ℂ) (b : Sample N) :=
  relative e β x z b * (f (loop e b) * density β k b.1)

lemma local_limit (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) (f : Line N → ℂ)
    (x : Base N) (z : ℂ) (b : Sample N) :
    Tendsto (fun j => localize e β j k f x z b) atTop (𝓝 (twisted e β k f x z b)) := by
  have u : Tendsto (fun j => Plane.charge β j k b.1) atTop (𝓝 (density β k b.1)) := by
    simp only [density,determinant,Int.natAbs_natCast,Plane.charge]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (polynomial_limit β b.1)).mul_const _
  have a := (local_relative e β x z b).mul (u.const_mul (f (loop e b)))
  refine a.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [← localize_zero e d _ _ _ _ x,localize,localize]
  have q := interaction_ne e d p j x b
  field_simp

end Charge

#print axioms Charge.local_limit

end YMCS.Torus.WilsonLoop.Time
