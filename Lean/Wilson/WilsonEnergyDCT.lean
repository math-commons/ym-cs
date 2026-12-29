import WilsonEnergyCell
/-!
# Convergence of the common discretization over the full open analytic strip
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

variable {E : ∀ n, Atoms n} {α β : FiniteMeasure Band}

variable {ρ σ : FiniteMeasure ℝ}

variable {y : ℝ}


theorem Laplace.approx_limit (p : Laplace ρ G) (v : z ∈ Quadrature.strip) :
    Tendsto (fun n => approx ρ n z) atTop (𝓝 (complexMGF id (ρ:Measure ℝ) z)) := by
  simp_rw [approx_eq]
  have d : Integrable (fun x => Real.exp (z.re*x)) (ρ:Measure ℝ) := p.moments v
  refine tendsto_integral_filter_of_dominated_convergence (l:=atTop)
    (F:=fun n x => Complex.exp (z * (label (bin n x):ℂ)))
    (f:=fun x : ℝ => Complex.exp (z * x)) (fun x => 1 + Real.exp (z.re*x))
    (Eventually.of_forall (fun n => ?_)) (Eventually.of_forall (fun n => ?_))
    ((integrable_const _).add d) ?_
  · exact ((measurable_of_countable (fun k : Bin n =>
        Complex.exp (z * (label k:ℂ)))).comp (measurable_bin n)).aestronglyMeasurable
  · refine Eventually.of_forall ?_
    intro x
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero]
    exact price n x z.re
  refine Eventually.of_forall ?_
  intro x
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (label_limit x)).const_mul z)

#print axioms Laplace.approx_limit
end YMCS.Torus.WilsonLoop.Profile.Quadrature
