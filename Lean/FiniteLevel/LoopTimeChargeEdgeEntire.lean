import LoopTimeChargeEdgeBound
/-!
# Separated continuation of a temporal face through independent row samples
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

variable {X : Type} [TopologicalSpace X] {h v : X → Line N} {A B : X → Links N}

lemma deformed_sep (x : Base N) (e : Plane.Edge N)
    (c : Continuous h) (d : Continuous v) (a : Continuous A) (b : Continuous B) :
    Separated (fun z y => deformed x e z (h y) (v y) (A y) (B y)) := by
  unfold deformed
  by_cases w : src e = x
  · simp only [w,ite_true]
    exact separate_shift (by unfold front;fun_prop) differentiable_id
  by_cases p : dst e = x
  · simp only [w,p,ite_false,ite_true]
    exact separate_shift (by unfold back;fun_prop) differentiable_id.neg
  simp only [w,p,ite_false]
  exact Separated.const (Complex.continuous_ofReal.comp (half_cont.comp
    (f:=fun y => (v y (src e))⁻¹ * A y e * v y (dst e) * (B y e)⁻¹) (by fun_prop)))

end Charge

#print axioms Charge.deformed_sep

end YMCS.Torus.WilsonLoop.Time
