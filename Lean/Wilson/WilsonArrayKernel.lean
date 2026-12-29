import WilsonArrayPin
/-!
# Analytic mixed entries on the open thermal strip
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
variable {W : ℕ → ℕ → ℝ → ℂ} (L : I → ℕ) (u : I → ℂ)
    (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))

variable {p q : ℕ} {B : Set ℝ}


def kernel (W : ℕ → ℕ → ℝ → ℂ) (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))
    (p q : ℕ) (z : ℂ) :=
  ∑ j, phase j / 4 * complexMGF id (phaseLaw W g c p q j : Measure ℝ) z

include g c

theorem kernel_strip (p q : ℕ) :
    AnalyticOnNhd ℂ (kernel W g c p q) strip := by
  intro z h
  exact Finset.analyticAt_fun_sum _ (fun j _ =>
    analyticAt_const.mul ((phase_law g c p q j).strip z h))

theorem kernel_on_real (p q : ℕ) (v : t ∈ interval) :
    kernel W g c p q t = W p q (1/2+t)-1 := by
  simp only [kernel,complexMGF_ofReal]
  exact matrix_transform g c p q v

theorem matrix_mass (p q : ℕ) :
    matrixLaw W g c p q Set.univ = W p q (1/2)-1 := by
  have r := kernel_on_real g c p q (t:=0) (by norm_num [interval])
  rw [matrix_apply g c _ _ MeasurableSet.univ,← add_zero (1/2:ℝ),← r]
  refine sum_congr rfl (fun j _ => congrArg (phase j / 4 * ·) ?_)
  simp only [Complex.ofReal_zero,complexMGF,zero_mul,Complex.exp_zero,integral_const,
    Complex.real_smul,mul_one]
  rfl

#print axioms kernel_strip
#print axioms kernel_on_real
#print axioms matrix_mass
end YMCS.Torus.WilsonLoop.Profile.Quadrature
