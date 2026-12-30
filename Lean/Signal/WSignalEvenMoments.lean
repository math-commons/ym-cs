import WSignalMomentPoint
/-!
# An explicit uniform lower bound on every even derivative in the thermal strip
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal

variable {r w s ε : ℝ} {μ : FiniteMeasure ℝ} {G : ℝ → ℝ}
    (h : 0 < r) (v : 0 < w) (t : s ∈ interval)

include t h in
theorem even_moment (p : Laplace μ G) (n : ℕ) :
    mass μ r w * (r^(2*n)*Real.exp (-w/2)) ≤ iteratedDeriv (2*n) G s := by
  have eq : mgf id (μ:Measure ℝ) =ᶠ[𝓝 s] G :=
    (isOpen_Ioo.eventually_mem t).mono p.represents
  rw [← eq.iteratedDeriv_eq (2*n),iteratedDeriv_mgf (p.room t)]
  have a := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (p.room t) (2*n)
  have b := (show Integrable (fun _ : ℝ => r^(2*n)*Real.exp (-w/2)) (μ:Measure ℝ) from
    integrable_const _).indicator (measurableSet_Ioo (a:=-w) (b:=-r))
  have u := integral_mono b a (moment_estimate h t n)
  rw [integral_indicator_const _ measurableSet_Ioo,smul_eq_mul] at u
  exact u

#print axioms even_moment
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
