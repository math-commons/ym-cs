import WilsonEnergyRefine
/-!
# Exact finite sums on the common frequency partition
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


def binSet (k : Bin n) : Set ℝ := {x | bin n x = k}

lemma binSet_meas (k : Bin n) : MeasurableSet (binSet k) :=
  (measurable_bin n) (measurableSet_singleton _)

lemma expand_bins (n : ℕ) (w : Bin n → ℂ) (x : ℝ) :
    w (bin n x) = ∑ k, (binSet k).indicator (fun _ => w k) x := by
  simp [Set.indicator,binSet]

theorem integrate_bins (ρ : FiniteMeasure ℝ) (n : ℕ) (w : Bin n → ℂ) :
    (∫ x : ℝ, w (bin n x) ∂(ρ:Measure ℝ)) =
      ∑ k, w k * (amount ρ (binSet k) : ℂ) := by
  simp_rw [expand_bins n w]
  rw [integral_finsetSum]
  · refine sum_congr rfl (fun k _ => ?_)
    rw [integral_indicator_const _ (binSet_meas _),Complex.real_smul,mul_comm]
    rfl
  intro k _
  exact (integrable_const _).indicator (binSet_meas _)

def approx (ρ : FiniteMeasure ℝ) (n : ℕ) (z : ℂ) :=
  ∑ k : Bin n, Complex.exp (z * (label k:ℂ)) * (amount ρ (binSet k):ℂ)

lemma approx_eq (ρ : FiniteMeasure ℝ) (n : ℕ) (z : ℂ) :
    approx ρ n z = ∫ x : ℝ, Complex.exp (z * (label (bin n x):ℂ)) ∂(ρ:Measure ℝ) :=
  (integrate_bins ρ n (fun k => Complex.exp (z * (label k:ℂ)))).symm

#print axioms binSet_meas
#print axioms expand_bins
#print axioms integrate_bins
#print axioms approx_eq
end YMCS.Torus.WilsonLoop.Profile.Quadrature
