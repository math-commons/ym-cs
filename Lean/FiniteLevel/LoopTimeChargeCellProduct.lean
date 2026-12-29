import LoopTimeChargeCells
/-!
# Time-ordering of the analytic Wilson determinant and reversal of rotations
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

open WilsonSlice TimeCycle

lemma Cells.product {n : ℕ} {X : Type} [TopologicalSpace X]
    {B : ℂ → X → Fin (n+1) → Mat I} (b : ∀ t, Cells (fun z x => B z x t)) :
    Cells (fun z x => Bridge.product (B z x)) := by
  suffices ∀ t, Cells (fun z x => partialProduct (B z x) t) from this _
  intro t
  induction t using Fin.induction with
  | zero => exact b 0
  | succ t ih =>
    simp only [first]
    exact (b _).mul ih

lemma turn_rev {S : Type} [Fintype S] [DecidableEq S] (g h : S → SU) :
    turn (colour (g*h)) = turn (colour h) * turn (colour g) := by
  simpa only [_root_.mul_inv_rev,inv_inv] using rep_mul rotation_fock h⁻¹ g⁻¹

end Charge

#print axioms Charge.Cells.product
#print axioms Charge.turn_rev

end YMCS.Torus.WilsonLoop.Time
