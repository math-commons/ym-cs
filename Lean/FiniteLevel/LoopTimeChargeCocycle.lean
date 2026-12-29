import LoopTimeChargeGradient
/-!
# Exact change from transported frames and seam to physical links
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

variable {G : Type} [Group G] {n : ℕ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

variable [ν.IsHaarMeasure]

variable [ν.IsMulRightInvariant]

lemma cocycle {B : G → (Fin (n+1) → G) → ℂ} (u : Continuous B.uncurry) :
    (∫ g, ∫ h, B (h 0) (between h g) ∂(iid ν (n+1)) ∂ν) =
      ∫ a, ∫ y, B a y ∂(iid ν (n+1)) ∂ν := by
  rw [← gradient ν u, rear ν (B:=fun z => B (z 0) (edges z))
    (u.comp ((continuous_apply 0).prodMk edges_cont)),integral_integral_swap,
      integral_integral_swap (μ:=ν) (ν:=iid ν (n+1))]
  · refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [snoc_head,between]
    exact integral_mul_right_eq_self
      (fun g => B (h 0) (edges (Fin.snoc h g))) (h 0)
  · exact (u.comp (((continuous_apply 0).comp snoc_cont).prodMk
      (edges_cont.comp snoc_cont))).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (u.comp (((continuous_apply 0).comp continuous_snd).prodMk
      between_cont)).integrable_of_hasCompactSupport (.of_compactSpace _)

end Charge

#print axioms Charge.cocycle

end YMCS.Torus.WilsonLoop.Time
