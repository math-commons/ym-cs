import QuadraticFrames
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
set_option autoImplicit false
open Filter Finset
open scoped Topology
namespace YMCS.HighForm
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {A : E →ₗ[ℝ] E} {B : F →ₗ[ℝ] F} {f : E → ℝ} {g : F → ℝ}

/-- The geometric identities for the two-sheet pullback L and sheet swap S.
The swap need only be known on sums and against invariant vectors. -/
structure DoubleChart (L : E →ₗ[ℝ] F) (S : F →ₗ[ℝ] F) : Prop where
  fix : ∀ x, S (L x) = L x
  span : ∀ y, ∃ z, L z = y + S y
  twice : ∀ x z, inner ℝ (L x) (L z) = 2*inner ℝ x z
  adj : ∀ x y, inner ℝ (L x) (S y) = inner ℝ (L x) y

variable {L : E →ₗ[ℝ] F} {S : F →ₗ[ℝ] F}

/-- Stationarity in all modes follows from stationarity downstairs,
deck symmetry, and exact restriction to repeated configurations. -/
theorem DoubleChart.critical (r : DoubleChart L S)
    (a : ∀ᶠ x in 𝓝 0, g (L x) = 2*f x) (b : ∀ᶠ y in 𝓝 0, g (S y) = g y)
    (h : HasFDerivAt f (0 : E →L[ℝ] ℝ) 0) (w : DifferentiableAt ℝ g 0) :
    HasFDerivAt g (0 : F →L[ℝ] ℝ) 0 := by
  have t (x : E) : Tendsto (fun u : ℝ => u • x) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_id.smul (continuous_const (y := x))).tendsto (0:ℝ))
  have d (y : F) : HasDerivAt (fun u : ℝ => g (u • y)) (fderiv ℝ g 0 y) 0 := by
    have q := hasDerivAt_id' (0:ℝ)
    have j := q.smul_const y
    simp only [one_smul] at j
    exact (show HasFDerivAt g (fderiv ℝ g 0) ((0:ℝ) • y) by simpa using w.hasFDerivAt).comp_hasDerivAt 0 j
  have e (x : E) : fderiv ℝ g 0 (L x) = 0 := by
    have j := (hasDerivAt_id' (0:ℝ)).smul_const x
    have y : HasDerivAt (fun u : ℝ => f (u • x)) 0 0 := by
      simpa using! (show HasFDerivAt f (0 : E →L[ℝ] ℝ) ((0:ℝ) • x) by simpa using h).comp_hasDerivAt 0 j
    apply (d (L x)).unique
    apply HasDerivAt.congr_of_eventuallyEq (by simpa using y.const_mul 2 :
      HasDerivAt (fun u : ℝ => 2*f (u • x)) 0 0)
    filter_upwards [t x |>.eventually a] with u hu
    rwa [map_smul] at hu
  have eq : fderiv ℝ g 0 = 0 := by
    ext y
    obtain ⟨z,hz⟩ := r.span y
    have sy : fderiv ℝ g 0 (S y) = fderiv ℝ g 0 y := by
      apply (d (S y)).unique
      apply (d y).congr_of_eventuallyEq
      have ty : Tendsto (fun u : ℝ => u • y) (𝓝 0) (𝓝 0) := by
        simpa using! ((continuous_id.smul (continuous_const (y := y))).tendsto (0:ℝ))
      filter_upwards [ty.eventually b] with u hu
      rwa [map_smul] at hu
    have he := e z
    rw [hz,map_add,sy] at he
    exact show fderiv ℝ g 0 y = 0 by linarith
  rw [← eq]
  exact w.hasFDerivAt

end
end YMCS.HighForm
