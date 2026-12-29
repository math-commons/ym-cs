import WilsonArrayMeasure
/-!
# Positive semidefinite spectral matrices on every Borel set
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


include g c

theorem matrix_quadratic (b : MeasurableSet B) :
    ∑ i, ∑ j, z i * conj (z j) * matrixLaw W g c (L i) (L j) B =
      (amount (distribution W g c L z) B : ℂ) := by
  let R := fun a : I × I × Fin 4 => phaseLaw W g c (L a.1) (L a.2.1) a.2.2
  let H := fun a : I × I × Fin 4 => phaseCurve W (L a.1) (L a.2.1) a.2.2
  let x := fun a : I × I × Fin 4 => (z a.1 * conj (z a.2.1)) * (phase a.2.2 / 4)
  have f (a) : Laplace (R a) (H a) := phase_law g c _ _ _
  have e (t : ℝ) (h : t ∈ interval) :
      ∑ a, x a * (H a t:ℂ) = (spectrum W L z t : ℂ) := by
    rw [← (distribution_law L z g c).represents _ h,combined_law L z g c t h,combo]
    simp only [Fintype.sum_prod_type,x,H]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [← phase_sum g _ _ h,mul_sum]
    exact sum_congr rfl (fun _ _ => by rw [mul_assoc])
  rw [← transfer f (distribution_law L z g c) x e B]
  simp only [Fintype.sum_prod_type,x,R,matrix_apply g c _ _ b,mul_sum,mul_assoc]

theorem matrix_positive (L : I → ℕ) (b : MeasurableSet B) :
    LinkRP.formPositive (fun i j => matrixLaw W g c (L i) (L j) B) := by
  intro z
  rw [matrix_quadratic L z g c b]
  exact_mod_cast amount_pos _ _

#print axioms matrix_quadratic
#print axioms matrix_positive
end YMCS.Torus.WilsonLoop.Profile.Quadrature
