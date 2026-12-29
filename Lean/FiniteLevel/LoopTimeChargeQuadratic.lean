import LoopTimeChargeRotation
/-!
# Initial derivative of a quadratic trigonometric expression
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

variable {X : Type} [TopologicalSpace X] {F G : ℝ → X → ℂ} {f g : X → ℂ}

def quadratic (t : ℝ) (a b c : ℂ) :=
  (Real.cos t:ℂ)^2*a + ((Real.sin t:ℂ)*Real.cos t)*b + (Real.sin t:ℂ)^2*c

lemma quadratic_jet {a b c : X → ℂ} (u : Continuous a) (v : Continuous b) (w : Continuous c) :
    Jet (fun t x => quadratic t (a x) (b x) (c x)) b := by
  have A := Jet.cosine (X:=X)
  have B := Jet.sine (X:=X)
  simpa [quadratic] using ((((A.pow 2).mul (Jet.const u)).add
    ((B.mul A).mul (Jet.const v))).add ((B.pow 2).mul (Jet.const w)))

end Charge

#print axioms Charge.quadratic_jet

end YMCS.Torus.WilsonLoop.Time
