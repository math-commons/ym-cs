import WilsonEnergyDCT
/-!
# Approximate the analytic mixed kernel using the same frequency windows in each entry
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

variable (r : I → ℂ)


def piecewise (W : ℕ → ℕ → ℝ → ℂ) (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))
    (p q n : ℕ) (z : ℂ) :=
  ∑ k : Bin n, Complex.exp (z * (label k:ℂ)) * matrixLaw W g c p q (binSet k)

include g c

lemma piecewise_eq (p q n : ℕ) (z : ℂ) :
    piecewise W g c p q n z =
      ∑ j, phase j / 4 * approx (phaseLaw W g c p q j) n z := by
  simp only [piecewise,matrix_apply g c _ _ (binSet_meas _),approx,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem piecewise_tendsto (p q : ℕ) (h : z ∈ strip) :
    Tendsto (fun n => piecewise W g c p q n z) atTop (𝓝 (kernel W g c p q z)) := by
  simp_rw [piecewise_eq g c]
  exact tendsto_finsetSum _ (fun j _ =>
    ((phase_law g c p q j).approx_limit h).const_mul _)

#print axioms piecewise_eq
#print axioms piecewise_tendsto
end YMCS.Torus.WilsonLoop.Profile.Quadrature
