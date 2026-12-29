import WilsonArrayTurn
/-!
# The matrix law is transposed under exact energy reflection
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

variable (v : ∀ i j, ∀ t ∈ Set.Ioo (0:ℝ) 1, W i j (1-t) = W j i t)


lemma amount_reflect (ρ : FiniteMeasure ℝ) (b : MeasurableSet B) :
    amount (ρ.map (fun x => -x)) B = amount ρ ((fun x => -x) ⁻¹' B) := by
  simp only [amount,FiniteMeasure.coeFn_def,FiniteMeasure.toMeasure_map,
    Measure.map_apply measurable_neg b]

include g c v

theorem quadratic_reverse (b : MeasurableSet B) :
    (∑ i, ∑ j, u i * conj (u j) * matrixLaw W g c (L i) (L j) ((fun x => -x) ⁻¹' B)) =
      ∑ i, ∑ j, u i * conj (u j) * matrixLaw W g c (L j) (L i) B := by
  rw [matrix_quadratic L u g c (measurable_neg b),← amount_reflect _ b,law_turn L u g c v,
    ← matrix_quadratic L (fun i => conj (u i)) g c b,sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [starRingEnd_self_apply,mul_comm (conj _)]

theorem matrix_reverse (p q : ℕ) (b : MeasurableSet B) :
    matrixLaw W g c p q ((fun x => -x) ⁻¹' B) = matrixLaw W g c q p B := by
  rw [← test_polar (fun i j => matrixLaw W g c i j ((fun x => -x) ⁻¹' B)) p q,
    ← test_polar (fun i j => matrixLaw W g c j i B) p q]
  exact sum_congr rfl (fun j _ => congrArg (phase j / 4 * ·)
    (quadratic_reverse ![p,q] (polar j) g c v b))

#print axioms amount_reflect
#print axioms quadratic_reverse
#print axioms matrix_reverse
end YMCS.Torus.WilsonLoop.Profile.Quadrature
