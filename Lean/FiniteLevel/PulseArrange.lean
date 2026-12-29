import PulseChange
/-!
# Haar integration of a gauge kick on a single temporal edge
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

namespace Pulse
open Charge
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
variable {K D : Rows X n → Rows G n → ℂ} [ν.IsMulRightInvariant]

omit [μ.IsHaarMeasure] in
lemma swap_row (a : Continuous K.uncurry) (b : Continuous D.uncurry) (r : G) :
    (∫ g, ∫ x, ∫ h, K x (between h g) * D x (kick r (h 0) (between h g))
      ∂(iid ν (n+1)) ∂(iid μ (n+1)) ∂ν) =
    ∫ x, ∫ e, ∫ v, K x (kick r⁻¹ e v) * D x v ∂(iid ν (n+1)) ∂ν ∂(iid μ (n+1)) := by
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact exchange ν (K:=K x) (D:=D x)
      (a.comp (continuous_const.prodMk continuous_id)) (b.comp (continuous_const.prodMk continuous_id)) r
  · apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    apply Bridge.cont
    have z : Continuous (fun t : (G × Rows X n) × Rows G n => between t.2 t.1.1) :=
      between_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have w := (kick_cont r).comp (((continuous_apply 0).comp continuous_snd).prodMk z)
    exact (a.comp ((continuous_snd.comp continuous_fst).prodMk z)).mul
      (b.comp ((continuous_snd.comp continuous_fst).prodMk w))

#print axioms swap_row

end Pulse
end YMCS.Torus.WilsonLoop.Time
