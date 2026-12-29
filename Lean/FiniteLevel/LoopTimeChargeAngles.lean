import LoopTimeChargeSeparatedMean
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
/-!
# Continuation from real gauge rotations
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

lemma along_angles {f g : ℂ → ℂ} (a : Differentiable ℂ f) (b : Differentiable ℂ g)
    (h : ∀ t, f (angle t) = g (angle t)) : f = g := by
  have u : Tendsto angle (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have v : Continuous angle := by unfold angle;fun_prop
      simpa [angle] using (v.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=({(0:ℝ)} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp [Set.mem_compl_iff,angle] at ht ⊢
      exact ht
  refine (a.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (b.differentiableOn.analyticOnNhd isOpen_univ) (z₀:=0) ?_
  intro e
  obtain ⟨t,c⟩ := (u.eventually e).exists
  exact c (h t)

end Charge

#print axioms Charge.along_angles

end YMCS.Torus.WilsonLoop.Time
