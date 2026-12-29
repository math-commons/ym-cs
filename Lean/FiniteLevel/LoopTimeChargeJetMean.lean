import LoopTimeChargeJet
/-!
# Differentiating a compact family of Haar integrals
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

variable {X : Type} [TopologicalSpace X] {F G : ℝ → X → ℂ} {f g : X → ℂ}

open Metric

lemma Jet.mean [MeasurableSpace X] [CompactSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (p : Jet F f) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, f x ∂μ) 0 := by
  obtain ⟨a,D,b,c,y⟩ := p
  obtain ⟨B,h⟩ := ((isCompact_closedBall (0:ℝ) 1).prod (isCompact_univ (X:=X))).bddAbove_image
    b.norm.continuousOn
  have v (s : ℝ) : Continuous (F s) := a.comp (continuous_const.prodMk continuous_id)
  have w : Continuous (D 0) := b.comp (continuous_const.prodMk continuous_id)
  rw [← funext y]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=fun _ => B) (ball_mem_nhds (0:ℝ) zero_lt_one)
    (Eventually.of_forall fun t => (v t).aestronglyMeasurable)
    ((v 0).integrable_of_hasCompactSupport (.of_compactSpace _)) w.aestronglyMeasurable
    (Eventually.of_forall fun x t ht => h (Set.mem_image_of_mem _ (Set.mk_mem_prod
      (ball_subset_closedBall ht) (Set.mem_univ x))))
    (integrable_const B) (Eventually.of_forall fun x s _ => c s x)).2

end Charge

#print axioms Charge.Jet.mean

end YMCS.Torus.WilsonLoop.Time
