import TrackSigned
/-!
# Remove the polynomial cutoff with a general continuous marked spin factor
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


open Plane
open Vacuum.Forest.Coupling
variable {n j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

lemma limit (p : 0 ≤ β) (q : Rotation _ _ ρ) (b : ∀ i, Continuous (B i)) :
    Tendsto (fun j => short e β j ρ B) atTop (𝓝 (sumPrior e β ρ B)) := by
  have t := full_cont e q b
  refine tendsto_integral_of_dominated_convergence (bound:=fun U => ‖full e ρ B U‖)
    (fun j => ((Complex.continuous_ofReal.comp (polynomial_cont β j)).mul t).aestronglyMeasurable)
    (t.norm.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_ ?_
  · exact fun j => Eventually.of_forall fun U => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (polynomial_pos p j U).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound p j U)
  · exact Eventually.of_forall fun U => (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (polynomial_limit β U)).mul_const (full e ρ B U)

#print axioms limit

end Track
end YMCS.Torus.WilsonLoop.Time
