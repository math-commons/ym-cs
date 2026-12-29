import LoopTimeChargeProduct
/-!
# Ordered products of matrices on independent slices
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

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ}

variable [DecidableEq I] {B : X → Mat I}

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma row_cont (h : Continuous B) : Continuous (fun x : Fin n → X =>
    rprod (fun i => B (x i))) :=
  rprod_cont.comp (continuous_pi fun i => h.comp (continuous_apply i))

lemma row_mean (h : Continuous B) (r : ℕ) :
    (∫ x, rprod (fun i => B (x i)) ∂(iid μ r)) = (∫ z, B z ∂μ)^r := by
  induction r with
  | zero => simp [rprod_zero]
  | succ n ih =>
    rw [head μ (row_cont h)]
    simp only [rprod_cons,Fin.cons_succ,Fin.cons_zero]
    simp_rw [right (iid μ n) _ (row_cont h),ih]
    rw [left μ _ h,pow_succ]

end Charge

#print axioms Charge.row_cont
#print axioms Charge.row_mean

end YMCS.Torus.WilsonLoop.Time
