import LoopTimeAuxCovLayers
/-!
# Gauge symmetry of the physical transfers with and without a spectator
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

variable {e : (N 2).val = n+1} {f h : Field N → ℂ} {ρ : Line N → Mat I} {σ : Line N → Mat J}
  {A : Links N → Mat I} {B : Links N → Mat J}

theorem fermion_covariant :
    Covariant (N:=N) (fun g => turn (colour g⁻¹)) Plane.M := by
  intro g X
  simp only [colour_inv]
  exact swap_layer (colour_unit g).1 (colour_unit g).2 (centre g X) (corner_turn g X)
    (planePSD _) (planePSD _)

theorem padded_covariant :
    Covariant (N:=N) (fun g => spinLink (colour g⁻¹)) planeWeight := by
  intro g X
  simp only [colour_inv]
  exact swap_sheet (colour_unit g).1 (colour_unit g).2 (centre g X) (corner_turn g X)
    (planePSD _) (planePSD _)

omit [DecidableEq I] [DecidableEq J] in
theorem Covariant.tensor (a : Covariant ρ A) (b : Covariant σ B) :
    Covariant (fun g => ρ g ⊗ₖ σ g) (fun X => A X ⊗ₖ B X) := by
  intro g X
  rw [← mul_kronecker_mul,← mul_kronecker_mul,a,b]

lemma static_covariant (x : Base N) :
    Covariant (wire x) (fun _ => 1) := fun _ _ => by simp

end Aux
end Charge

#print axioms Charge.Aux.fermion_covariant
#print axioms Charge.Aux.padded_covariant
#print axioms Charge.Aux.Covariant.tensor
#print axioms Charge.Aux.static_covariant

end YMCS.Torus.WilsonLoop.Time
