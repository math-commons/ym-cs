import WilsonArrayWindow
/-!
# The spectral array is the unique array with the prescribed positive quadratic laws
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


def Realizes (W : ℕ → ℕ → ℝ → ℂ) (M : ℕ → ℕ → ComplexMeasure ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (L : I → ℕ) (z : I → ℂ),
    ∃ ρ, Laplace ρ (spectrum W L z) ∧ ∀ B, MeasurableSet B →
      ∑ i, ∑ j, z i * conj (z j) * M (L i) (L j) B = (amount ρ B : ℂ)

include g c in
theorem matrix_realizes : Realizes W (matrixLaw W g c) :=
  fun L z => ⟨_,distribution_law L z g c,fun _ b => matrix_quadratic L z g c b⟩

lemma test_polar (A : ℕ → ℕ → ℂ) (p q : ℕ) :
    ∑ j, phase j / 4 * (∑ r, ∑ s,
      polar j r * conj (polar j s) * A (![p,q] r) (![p,q] s)) = A p q := by
  simp [polar,phase,Fin.sum_univ_succ]
  linear_combination ((A q p - A p q)/2) * Complex.I_sq

include g c in
theorem matrix_unique : ∃! M, Realizes W M := by
  refine ⟨_,matrix_realizes g c,?_⟩
  intro M h
  funext p q
  ext1 B b
  rw [matrix_apply g c _ _ b]
  refine Eq.trans (test_polar (fun r s => M r s B) p q).symm ?_
  refine sum_congr rfl (fun j _ => congrArg (phase j / 4 * ·) ?_)
  obtain ⟨ρ,d,a⟩ := h ![p,q] (polar j)
  rw [a B b,d.unique (phase_law g c p q j)]

#print axioms Realizes
#print axioms matrix_realizes
#print axioms matrix_unique
end YMCS.Torus.WilsonLoop.Profile.Quadrature
