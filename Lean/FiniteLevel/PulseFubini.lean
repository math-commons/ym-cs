import PulseForce
/-!
# Uniform comparison over a Haar-distributed frame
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

lemma average_norm {P Q : Sample N → ℂ} (a : Continuous P) (b : Continuous Q)
    {M : ℝ} (h : ∀ l : Line N, ‖(∫ U, P (U,l) ∂prior N) - (∫ U, Q (U,l) ∂prior N)‖ ≤ M) :
    ‖(∫ s, P s ∂lawSample N) - (∫ s, Q s ∂lawSample N)‖ ≤ M := by
  have y : Continuous (fun s => P s - Q s) := a.sub b
  have v (l : Line N) : ‖∫ U, P (U,l) - Q (U,l) ∂prior N‖ ≤ M := by
    have r : Continuous (fun U : Field N => P (U,l)) := a.comp (continuous_id.prodMk continuous_const)
    have u : Continuous (fun U : Field N => Q (U,l)) := b.comp (continuous_id.prodMk continuous_const)
    rw [integral_sub (r.integrable_of_hasCompactSupport (.of_compactSpace _))
      (u.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact h l
  rw [← integral_sub (a.integrable_of_hasCompactSupport (.of_compactSpace _))
    (b.integrable_of_hasCompactSupport (.of_compactSpace _)),lawSample,
    integral_prod_symm _ (y.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simpa using norm_integral_le_of_norm_le_const (μ:=upright N) (Eventually.of_forall v)

#print axioms average_norm

end Pulse
end YMCS.Torus.WilsonLoop.Time
