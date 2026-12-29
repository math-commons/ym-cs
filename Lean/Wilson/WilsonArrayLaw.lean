import WilsonArrayUnique
/-!
# The unique energy law of any finite complex combination of mixed Wilson observables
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


def spectrum (W : ℕ → ℕ → ℝ → ℂ) (L : I → ℕ) (z : I → ℂ) (t : ℝ) :=
  (combo W L z (1/2+t)).re

include g c

theorem unique_superposition :
    ∃! ρ, Laplace ρ (spectrum W L z) := by
  obtain ⟨ρ,p⟩ := (prof_valid L z g c).laplace
  have d : Laplace ρ (spectrum W L z) :=
    p.congr (fun _ _ => by dsimp only [prof,spectrum]; ring)
  exact ⟨ρ,d,fun _ h => h.unique d⟩

def distribution (W : ℕ → ℕ → ℝ → ℂ)
    (g : JointPositive W) (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))
    (L : I → ℕ) (z : I → ℂ) :=
  (unique_superposition L z g c).exists.choose

theorem distribution_law : Laplace (distribution W g c L z) (spectrum W L z) :=
  (unique_superposition L z g c).exists.choose_spec

theorem combined_law (t : ℝ) (v : t ∈ interval) :
    (↑(mgf id (distribution W g c L z : Measure ℝ) t):ℂ) =
      combo W L z (1/2+t) := by
  rw [(distribution_law L z g c).represents _ v]
  have y := prof_combo L z g (t:=1/2+t) ⟨by linarith [v.1],by linarith [v.2]⟩
  rw [prof,Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left] at y
  exact y

#print axioms unique_superposition
#print axioms distribution
#print axioms distribution_law
#print axioms combined_law
end YMCS.Torus.WilsonLoop.Profile.Quadrature
