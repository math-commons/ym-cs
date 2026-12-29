import LoopTimeAuxWireTrace
/-!
# Spatial weights, gauge representations, and their unmarked thermal traces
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

structure Representation (e : (N 2).val = n+1) (f : Field N → ℂ)
    (ρ : Line N → Mat I) (M : Links N → Mat I) : Prop where
  rotation : Rotation _ _ ρ
  continuous : Continuous M
  positive (X) : (M X).PosSemidef
  identity (U) : trace (Bridge.product (fun t => ρ (line e U t)⁻¹ * M (Plane.links e U t))) = f U

variable (e : (N 2).val = n+1)

def signal (x : Base N) (U : Field N) : ℂ := (winding e x U).val.trace + 1

def circuits (L : List (Base N)) (U : Field N) : ℂ := (L.map (fun x => signal e x U)).prod

lemma wire_rep (x : Base N) :
    Representation e (signal e x) (wire x) (fun _ => 1) := by
  refine ⟨wire_rotation x,continuous_const,fun _ => PosSemidef.one,fun U => ?_⟩
  simp only [Matrix.mul_one]
  exact wire_trace e x U

lemma fermion_rep :
    Representation e (fun U => (dirac U).det) (fun g => turn (colour g⁻¹)) Plane.M := by
  refine ⟨rotation_fock,M_continuous,M_positive,fun U => ?_⟩
  simp only [inv_inv]
  exact (trace_identity e U).symm

end Aux
end Charge

#print axioms Charge.Aux.wire_rep
#print axioms Charge.Aux.fermion_rep

end YMCS.Torus.WilsonLoop.Time
