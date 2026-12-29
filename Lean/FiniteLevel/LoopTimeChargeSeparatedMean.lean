import LoopTimeChargeSeparatedOps
/-!
# Exact entire continuation after compact integration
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

namespace Separated

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

lemma entire {F : ℂ → X → ℂ} (a : Separated F) :
    Differentiable ℂ (fun z => ∫ x, F z x ∂μ) := by
  obtain ⟨I,i,u,v,t,h,e⟩ := a
  have r (z : ℂ) : (∫ x, F z x ∂μ) = ∑ i, u i z * ∫ x, v i x ∂μ := by
    simp_rw [e]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    exact fun i _ => (continuous_const.mul (h i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [r]
  exact Differentiable.fun_sum (fun i _ => (t i).mul (differentiable_const _))

end Separated

end Charge

#print axioms Charge.Separated.entire

end YMCS.Torus.WilsonLoop.Time
