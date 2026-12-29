import LoopTimeAuxActual
/-!
# Upper and lower Wilson rows including the antiperiodic seam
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

variable (v : T n → Line N)
    (A : Mat (Plane.Path N n ⊕ Plane.Path N n)) (y : Base N) (t : T n)
    (j : Color) (b : Plane.Path N n ⊕ Plane.Path N n)

lemma upper_row :
    (GaugeTime.change (fun r => colour (v r)) * A) (.inl ((j,y),t)) b =
    ∑ k, (v t y).val j k * A (.inl ((k,y),t)) b := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [GaugeTime.change,fromBlocks_apply₁₂,Matrix.zero_apply,zero_mul,
    Finset.sum_const_zero,add_zero,fromBlocks_apply₁₁,blockDiagonal_apply]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rw [Fintype.sum_prod_type]
  simp only [colour,blockDiagonal_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

def edgeSign (t : T n) : ℂ := if t=Fin.last n then -1 else 1

lemma lower_row :
    (GaugeTime.change (fun r => colour (v r)) * A)
       (.inr ((j,y),finRotate _ t)) b = edgeSign t * A (.inr ((j,y),t)) b := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [GaugeTime.change,fromBlocks_apply₂₁,Matrix.zero_apply,zero_mul,
    Finset.sum_const_zero,zero_add,fromBlocks_apply₂₂,YMCS.Seam.seam_entry]
  rw [Finset.sum_eq_single_of_mem ((j,y),t) (mem_univ _)]
  · simp [YMCS.Seam.move,edgeSign]
  intro a _ h
  rw [if_neg,zero_mul]
  change YMCS.Seam.move _ _ ((j,y),t) ≠ YMCS.Seam.move _ _ a
  exact (YMCS.Seam.move _ _).injective.ne h.symm

end Aux
end Charge

#print axioms Charge.Aux.upper_row
#print axioms Charge.Aux.lower_row

end YMCS.Torus.WilsonLoop.Time
