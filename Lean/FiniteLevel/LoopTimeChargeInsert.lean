import LoopTimeChargeResponse
/-!
# Positivity of all positive-type insertions under the exact signed density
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

def inserted (β : ℝ) (k : ℕ) (f : Line N → ℂ) :=
  ∫ b, f (loop e b) * density β k b.1 ∂lawSample N

lemma response_zero (β : ℝ) (k : ℕ) (f : Line N → ℂ) (x : Base N) :
    response e β k f x 0 = inserted e β k f := by
  simp only [response,twisted,relative_zero,one_mul,inserted]

lemma inserted_pos (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) {f : Line N → ℂ}
    (h : PositiveType f) : 0 ≤ inserted e β k f := by
  rw [← response_zero e β k f 0]
  refine ge_of_tendsto (response_limit e d p k h.cont 0 0) (Eventually.of_forall fun j => ?_)
  have u := localize_angle e d p j k h.cont 0 0
  simp only [angle,Complex.ofReal_zero,zero_mul,pin_zero] at u
  rw [u]
  exact test_pos p _ _ _ h

end Charge

#print axioms Charge.response_zero
#print axioms Charge.inserted_pos

end YMCS.Torus.WilsonLoop.Time
