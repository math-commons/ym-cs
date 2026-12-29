import LoopTimeChargeSourceEntire
/-!
# Differentiate a compact integral through finite analytic coefficients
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
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {F : ℂ → X → ℂ}

lemma weighted_deriv (a : Separated F) {g : X → ℂ} (u : Continuous g) :
    HasDerivAt (fun z => ∫ x, g x * F z x ∂μ)
      (∫ x, g x * deriv (fun z => F z x) 0 ∂μ) 0 := by
  obtain ⟨I,i,v,w,p,q,h⟩ := a
  have y (r : I → ℂ) :
      (∫ x, g x * ∑ j, r j * w j x ∂μ) = ∑ j, r j * ∫ x, g x * w j x ∂μ := by
    simp_rw [mul_sum,mul_left_comm (g _) (r _)]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    exact fun j _ => (continuous_const.mul (u.mul (q j))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have d (x : X) : deriv (fun z => F z x) 0 =
      ∑ j, deriv (v j) 0 * w j x := by
    simp_rw [h]
    exact (HasDerivAt.fun_sum (fun j _ => ((p j 0).hasDerivAt.mul_const (w j x)))).deriv
  simp_rw [d,h,y]
  exact HasDerivAt.fun_sum fun j _ => (p j 0).hasDerivAt.mul_const _

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma cont_deriv (a : Separated F) : Continuous (fun x => deriv (fun z => F z x) 0) := by
  obtain ⟨I,i,v,w,p,q,h⟩ := a
  have d (x : X) : deriv (fun z => F z x) 0 =
      ∑ j, deriv (v j) 0 * w j x := by
    simp_rw [h]
    exact (HasDerivAt.fun_sum (fun j _ => ((p j 0).hasDerivAt.mul_const (w j x)))).deriv
  simp_rw [d]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (q j)

end Separated

end Charge

#print axioms Charge.Separated.weighted_deriv
#print axioms Charge.Separated.cont_deriv

end YMCS.Torus.WilsonLoop.Time
