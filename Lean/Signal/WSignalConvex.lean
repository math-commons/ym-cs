import WSignalEvenMoments
import Mathlib.Analysis.Convex.Deriv
/-!
# Strict convexity on the whole interior, including all even derivatives
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal

variable {r w s ε : ℝ} {μ : FiniteMeasure ℝ} {G : ℝ → ℝ}
    (h : 0 < r) (v : 0 < w) (t : s ∈ interval)

theorem law_derivative (p : Laplace μ G) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n G) interval := by
  intro s u
  have eq : mgf id (μ:Measure ℝ) =ᶠ[𝓝 s] G :=
    (isOpen_Ioo.eventually_mem u).mono p.represents
  exact (analyticAt_iteratedDeriv_mgf (p.room u) n).congr (eq.iteratedDeriv n)

include h in
theorem strict (p : Laplace μ G) (m : 0 < mass μ r w) (n : ℕ) :
    StrictConvexOn ℝ interval (iteratedDeriv (2*n) G) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) (law_derivative p _).continuousOn ?_
  intro s u
  have a := even_moment h u p (w:=w) (n+1)
  rw [show 2*(n+1) = 2*n+1+1 by omega,iteratedDeriv_succ,iteratedDeriv_succ] at a
  exact lt_of_lt_of_le (by positivity) a

#print axioms law_derivative
#print axioms strict
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
