import WilsonMomentUnique
import Mathlib.Probability.Moments.MGFAnalytic
/-!
# Interior analyticity and all derivative moments for centered thermal Wilson readings
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}


def turning (G : ℝ → ℝ) (x : ℝ) := 2*(G (1/2+x)-1)

variable (p : Spectral G μ)
include p

theorem analytic_profile : AnalyticOnNhd ℝ G (Set.Ioo 0 1) := by
  intro x hx
  have a (y : ℝ) (v : y ∈ Set.Ioo (0:ℝ) 1) : y-1/2 ∈ interval :=
    ⟨by linarith [v.1],by linarith [v.2]⟩
  have b := (analyticAt_mgf (open_exp p (a x hx))).comp (f:=fun y => y-1/2)
    (analyticAt_id.sub analyticAt_const)
  refine (b.div_const (c:=2) |>.add (analyticAt_const (v:=1))).congr ?_
  filter_upwards [isOpen_Ioo.eventually_mem hx] with y v
  change mgf id (bilateral μ) (y-1/2) / 2 + 1 = G y
  rw [(laplace p (a y v)).2,show 1/2+(y-1/2) = y by ring]
  ring

theorem derivatives (v : t ∈ interval) (j : ℕ) :
    Integrable (fun x : ℝ => x^j * Real.exp (t*x)) (bilateral μ) ∧
    iteratedDeriv j (turning G) t =
      ∫ x : ℝ, x^j * Real.exp (t*x) ∂bilateral μ := by
  have e : turning G =ᶠ[𝓝 t] mgf id (bilateral μ) :=
    (isOpen_Ioo.eventually_mem v).mono (fun _ h => (laplace p h).2.symm)
  rw [e.iteratedDeriv_eq j,iteratedDeriv_mgf (open_exp p v)]
  exact ⟨integrable_pow_mul_exp_of_mem_interior_integrableExpSet (open_exp p v) j,rfl⟩

#print axioms turning
#print axioms analytic_profile
#print axioms derivatives
end YMCS.Torus.WilsonLoop.Profile.Quadrature
