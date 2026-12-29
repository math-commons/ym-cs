import LoopTimeChargeLower
/-!
# Multiplication and compact averaging of finite matrix-valued kernels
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
variable {G X : Type} [TopologicalSpace G] [TopologicalSpace X]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [CompactSpace X]
    [SecondCountableTopology G] [SecondCountableTopology X]
    [MeasurableSpace G] [MeasurableSpace X] [BorelSpace G] [BorelSpace X]
    (μ : Measure X) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure]

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [CompactSpace Z]
  [BorelSpace Z] (m : Measure Z) [IsProbabilityMeasure m]
  {B : Z → Mat I}
lemma intm (h : Continuous B) : Integrable B m :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma left (A : Mat I) (h : Continuous B) :
    (∫ z, A * B z ∂m) = A * (∫ z, B z ∂m) := by
  simpa only [Matrix.mul_one] using Strip.mean_sandwich (intm m h) A 1

lemma right (A : Mat I) (h : Continuous B) :
    (∫ z, B z * A ∂m) = (∫ z, B z ∂m) * A := by
  simpa only [Matrix.one_mul] using Strip.mean_sandwich (intm m h) 1 A

lemma smooth {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y]
    {F : Y → Z → Mat I} (h : Continuous F.uncurry) :
    Continuous (fun y => ∫ z, F y z ∂m) := by
  have t := continuous_parametric_integral_of_continuous (μ:=m) h isCompact_univ
  rwa [Measure.restrict_univ] at t

lemma collapse {F : X → Z → Mat I} (h : Continuous F.uncurry) :
    (∫ x, ∫ z, F x z ∂m ∂μ) = ∫ p, F p.1 p.2 ∂(μ.prod m) :=
  integral_integral (intm _ h)

lemma average_pos (h : Continuous B) (p : ∀ x, (B x).PosSemidef) :
    (∫ z, B z ∂m).PosSemidef := Strip.mean_pos (intm m h) p

end Charge

#print axioms Charge.intm
#print axioms Charge.left
#print axioms Charge.right
#print axioms Charge.smooth
#print axioms Charge.collapse
#print axioms Charge.average_pos

end YMCS.Torus.WilsonLoop.Time
