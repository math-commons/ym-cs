import WilsonArrayPolar
import Mathlib.MeasureTheory.Measure.Complex
/-!
# The complex measure associated to each ordered pair of Wilson contours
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

open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ} (L : I → ℕ) (z : I → ℂ)
    (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))

variable {p q : ℕ} {B : Set ℝ}


def complexify (ρ : FiniteMeasure ℝ) : ComplexMeasure ℝ :=
  (ρ:Measure ℝ).toSignedMeasure.toComplexMeasure 0

lemma complexify_apply (ρ : FiniteMeasure ℝ) (b : MeasurableSet B) :
    complexify ρ B = (amount ρ B : ℂ) := by
  rw [complexify,SignedMeasure.toComplexMeasure_apply,Measure.toSignedMeasure_apply_measurable b]
  rfl

def matrixLaw (W : ℕ → ℕ → ℝ → ℂ) (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)) (p q : ℕ) : ComplexMeasure ℝ :=
  ∑ j, (phase j / 4) • complexify (phaseLaw W g c p q j)

include g c

lemma matrix_apply (p q : ℕ) (b : MeasurableSet B) :
    matrixLaw W g c p q B = ∑ j, phase j / 4 * (amount (phaseLaw W g c p q j) B : ℂ) := by
  simp only [matrixLaw,Fin.sum_univ_succ,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    complexify_apply _ b,Finset.univ_eq_empty,Finset.sum_empty,_root_.zero_apply]

theorem matrix_transform (p q : ℕ) (v : t ∈ interval) :
    ∑ j, phase j / 4 * (↑(mgf id (phaseLaw W g c p q j : Measure ℝ) t):ℂ) =
      W p q (1/2+t) - 1 := by
  refine Eq.trans ?_ (phase_sum g p q v)
  exact sum_congr rfl (fun j _ => congrArg (phase j / 4 * ·)
    (congrArg Complex.ofReal ((phase_law g c p q j).represents _ v)))

#print axioms complexify
#print axioms complexify_apply
#print axioms matrixLaw
#print axioms matrix_apply
#print axioms matrix_transform
end YMCS.Torus.WilsonLoop.Profile.Quadrature
