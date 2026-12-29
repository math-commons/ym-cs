import LoopTimeChargeSpin
/-!
# Pairing independent spatial links with the Haar frames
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

variable {X G : Type} [Group X] [Group G] [TopologicalSpace X] [TopologicalSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup G] [CompactSpace X] [CompactSpace G]
    [MeasurableSpace X] [MeasurableSpace G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    (μ : Measure X) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] {n : ℕ}

def pairRows (z : (Fin n → X) × (Fin n → G)) := fun i => (z.1 i,z.2 i)

lemma pair_law : MeasurePreserving pairRows ((iid μ n).prod (iid ν n))
    (iid (μ.prod ν) n) := by
  refine preserve (by unfold pairRows; fun_prop) rfl (fun _ _ => rfl) ?_
  exact fun z => ⟨(fun i => (z i).1,fun i => (z i).2),rfl⟩

lemma pair_mean {B : (Fin n → X × G) → ℂ} (u : Continuous B) :
    (∫ z, B z ∂(iid (μ.prod ν) n)) =
      ∫ x, ∫ h, B (fun i => (x i,h i)) ∂(iid ν n) ∂(iid μ n) := by
  rw [← (pair_law (n:=n) μ ν).map_eq,integral_map
    (pair_law μ ν).measurable.aemeasurable u.aestronglyMeasurable]
  apply integral_prod
  exact (u.comp (show Continuous pairRows by unfold pairRows; fun_prop)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

end Charge

#print axioms Charge.pair_law
#print axioms Charge.pair_mean

end YMCS.Torus.WilsonLoop.Time
