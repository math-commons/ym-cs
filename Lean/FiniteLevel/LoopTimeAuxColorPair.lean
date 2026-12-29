import LoopTimeAuxPhysicalRows
/-!
# Parallel transport through temporal color rotation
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

def colorPair (Q : SU) (f : Color → Color → ℂ) := ∑ i, ∑ j, f i j * Q.val i j

lemma colorPair_change (Q Z : SU) (f : Color → Color → ℂ) :
    colorPair Q (fun i j => ∑ k, Z.val j k * f i k) = colorPair (Q*Z) f := by
  change _ = ∑ i, ∑ j, f i j * (Q.val * Z.val) i j
  unfold colorPair
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma colorPair_scale (Q : SU) (f : Color → Color → ℂ) (c : ℂ) :
    colorPair Q (fun i j => c * f i j) = c * colorPair Q f := by
  simp only [colorPair,Finset.mul_sum,mul_assoc]

end Aux
end Charge

#print axioms Charge.Aux.colorPair_change
#print axioms Charge.Aux.colorPair_scale

end YMCS.Torus.WilsonLoop.Time
