import WilsonCubicSpectrum
import Mathlib.Probability.Moments.ComplexMGF
/-!
# An actual bilateral Laplace representation on the open thermal strip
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


def energy (ε : ℝ) (x : Band) : ℝ := ε * Real.log x.val

lemma meas_energy (ε : ℝ) : Measurable (energy ε) :=
  measurable_const.mul (Real.measurable_log.comp measurable_subtype_coe)

def half (μ : FiniteMeasure Band) (ε : ℝ) := (μ:Measure Band).map (energy ε)

def bilateral (μ : FiniteMeasure Band) := half μ 1 + half μ (-1)

instance (μ : FiniteMeasure Band) : IsFiniteMeasure (bilateral μ) := by
  unfold bilateral half
  infer_instance

variable (p : Spectral G μ)
include p

theorem direction (h : -(1/2) < ε*t) :
    Integrable (fun x => Real.exp (t*x)) (half μ ε) ∧
    (∫ x, Real.exp (t*x) ∂half μ ε) = heat μ (ε*t) := by
  have r : (fun x => Real.exp (t*x)) ∘ energy ε =ᵐ[(μ:Measure Band)]
      (fun x : Band => x.val^(ε*t)) := by
    filter_upwards [p.positive] with x hx
    dsimp only [Function.comp_apply,energy]
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  unfold half
  constructor
  · exact (integrable_map_measure (by fun_prop) (meas_energy ε).aemeasurable).2
      ((p.moments _ h).congr r.symm)
  rw [integral_map (meas_energy ε).aemeasurable (by fun_prop)]
  exact integral_congr_ae r

theorem laplace (v : t ∈ Set.Ioo (-(1/2):ℝ) (1/2)) :
    t ∈ integrableExpSet id (bilateral μ) ∧
    mgf id (bilateral μ) t = 2*(G (1/2+t)-1) := by
  have a := direction p (t:=t) (ε:=1) (by simpa using v.1)
  have b := direction p (t:=t) (ε:=-1) (by simpa using v.2)
  refine ⟨integrable_add_measure.mpr ⟨a.1,b.1⟩,?_⟩
  have k := p.read (1/2+t) ⟨by linarith [v.1],by linarith [v.2]⟩
  simp only [mgf,id_eq,bilateral]
  rw [integral_add_measure a.1 b.1,a.2,b.2,one_mul,neg_one_mul,← k]
  ring_nf

#print axioms energy
#print axioms bilateral
#print axioms direction
#print axioms laplace
end YMCS.Torus.WilsonLoop.Profile.Quadrature
