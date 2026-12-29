import PulseFlip
import PulseRemainder
/-!
# The local response is even with an error quadratic in the shift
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

lemma Band.quadratic {D : ℝ} {f : ℝ → ℂ} {g : ℂ → ℂ} (a : Band D f)
    (r : ∀ t, f (-t) = f t)
    (d : Differentiable ℂ g) (u : ∀ t, g (angle t) = f t) {z : ℂ} (v : D*‖z‖ ≤ 1) :
    ‖g z - g 0‖ ≤ (D*‖z‖)^2 * (g 0).re := by
  have h : (fun z => g (-z)) = g := by
    apply along_angles (d.comp differentiable_id.neg) d
    intro t
    change g (-angle t) = g (angle t)
    rw [show -angle t = angle (-t) by simp [angle],u,u,r]
  obtain ⟨I,i,F,w⟩ := a
  have y := along_angles d F.entire (fun t => (u t).trans (w t))
  rw [y]
  apply F.flat v
  rw [← y]
  exact congrFun h z

theorem quadratic (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) (x : Base N) {z : ℂ}
    (v : 2*k*‖z‖ ≤ 1) :
    ‖shifted e β k x z - Z N β k‖ ≤ (2*k*‖z‖)^2 * ‖Z N β k‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Complex.re_le_norm (Z N β k)) (sq_nonneg (2*k*‖z‖)))
  rw [← baseline e β k x]
  have h := shifted_limit e d p k x
  refine le_of_tendsto_of_tendsto ((h z).sub (h 0)).norm
    ((Complex.continuous_re.continuousAt.tendsto.comp (h 0)).const_mul _)
    (Eventually.of_forall fun j => ?_)
  exact (test_form p j k n x).quadratic (symmetry β j k n x) ((sep e p j k x).entire _)
    (reblocked e d p j k x) v

#print axioms Band.quadratic
#print axioms quadratic

end Pulse
end YMCS.Torus.WilsonLoop.Time
