import UniformAngleBall
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A critical equation transforms by the local change of variables.
If the target derivative were nonzero, the target would automatically be differentiable. -/
theorem transport {f g : E → ℝ} {J K : E → E} {x : E}
    (a : DifferentiableAt ℝ J x) (b : DifferentiableAt ℝ K (J x))
    (c : K ∘ J =ᶠ[𝓝 x] id) (d : J ∘ K =ᶠ[𝓝 (J x)] id)
    (v : g ∘ J =ᶠ[𝓝 x] f) (s : fderiv ℝ f x = 0) :
    fderiv ℝ g (J x) = 0 := by
  by_cases h : DifferentiableAt ℝ g (J x)
  · have j := h.comp x a
    have e : DifferentiableAt ℝ f x := j.congr_of_eventuallyEq v.symm
    have eq : K (J x) = x := c.self_of_nhds
    have k := b.continuousAt.tendsto
    rw [eq] at k
    have w₀ : HasFDerivAt f (0 : E →L[ℝ] ℝ) (K (J x)) := by rw [eq,← s]; exact e.hasFDerivAt
    have w := w₀.comp (J x) b.hasFDerivAt
    have z := v.symm.comp_tendsto k
    refine ((w.congr_of_eventuallyEq ?_).fderiv).trans (by simp)
    filter_upwards [z,d] with u hu du
    change f (K u) = g (J (K u)) at hu
    change J (K u) = u at du
    rw [du] at hu
    exact hu.symm
  · exact fderiv_zero_of_not_differentiableAt h

end
end YMCS.Torus.Vacuum.Slice.Continuation
