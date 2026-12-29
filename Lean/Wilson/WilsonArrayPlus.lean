import WilsonArrayLaw
/-!
# Positive combinations preserve both the analytic strip and the exact transform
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

variable {U : I → ℝ → ℝ} {R : I → FiniteMeasure ℝ}


theorem Laplace.plus (p : Laplace ρ G) (q : Laplace σ H) :
    Laplace (ρ+σ) (fun t => G t + H t) := by
  constructor
  · intro t h
    exact integrable_add_measure.mpr ⟨p.moments h,q.moments h⟩
  intro t h
  rw [← p.represents t h,← q.represents t h]
  exact integral_add_measure (p.moments h) (q.moments h)

theorem Laplace.scale (p : Laplace ρ G) (x : ℝ≥0) :
    Laplace (x • ρ) (fun t => x.val * G t) := by
  constructor
  · intro t h
    exact Integrable.smul_measure_nnreal (p.moments h)
  intro t h
  rw [← p.represents t h,mgf,mgf,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
  rfl

theorem Laplace.empty : Laplace 0 (fun _ => 0) := by
  constructor
  · intro t _
    exact integrable_zero_measure
  intro t _
  simp [mgf]

omit [Fintype I] in
theorem Laplace.weighted (p : ∀ i, Laplace (R i) (U i)) (x : I → ℝ≥0) (a : Finset I) :
    Laplace (∑ i ∈ a, x i • R i) (fun t => ∑ i ∈ a, (x i:ℝ) * U i t) := by
  induction a using Finset.induction_on with
  | empty => simpa using Laplace.empty
  | @insert i a h ih =>
    simp only [sum_insert h]
    exact ((p i).scale (x i)).plus ih

#print axioms Laplace.plus
#print axioms Laplace.scale
#print axioms Laplace.empty
#print axioms Laplace.weighted
end YMCS.Torus.WilsonLoop.Profile.Quadrature
