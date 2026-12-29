import LoopTimeChargeSlice
/-!
# The representation convention with a transported temporal twist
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

variable {G : Type} [Group G] [TopologicalSpace G] {ρ : G → Mat J}

lemma rep_mul (q : Rotation G J ρ) (a b : G) :
    ρ (a*b) = ρ a * ρ b := by
  have h := q.cancel a⁻¹ (a*b)
  rw [q.inverse,inv_inv,inv_mul_cancel_left] at h
  exact h.symm

lemma between_rep (q : Rotation G J ρ) (a b r : G) :
    (ρ b)ᴴ * ρ r⁻¹ * ρ a = ρ ((a⁻¹*(r*b))⁻¹) := by
  rw [q.inverse,← rep_mul q,← rep_mul q]
  simp [_root_.mul_inv_rev]

end Charge

#print axioms Charge.rep_mul
#print axioms Charge.between_rep

end YMCS.Torus.WilsonLoop.Time
