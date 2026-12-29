import LoopStepThermalCost
/-!
# A normalized thermal stop with arbitrary marked test values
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

namespace Step
open Reference Vacuum.Forest

namespace Thermal
open YMCS.Marked.FiniteLevel.Depth YMCS.Contour Real
variable {D : YMCS.Marked.FiniteLevel.Depth.Data} {n i j : ℕ} {a : ℕ → ℝ} {C : ℝ}

namespace Witness

variable (w : Witness D n a C)
include w


variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : ℕ → G} {F₀ : G}

omit [NormedSpace ℂ G] in
/-- The open-edge tests can change type at every step. Only the resulting
marked integrals appear. A stop may be strictly before the final grid. -/
theorem stop (v : i ≤ n)
    (start : ‖F₀ - F 0‖ ≤ exp (C*a 0) * (exp (-4*C*a 0) * D.T 0))
    (between : ∀ j, j < i → ‖F j - F (j+1)‖ ≤ exp (C*a j) * (D.h j * D.M j)) :
    ‖F₀ - F i‖ ≤ 2 * exp (-C*a i) * ‖D.original‖ := by
  induction i with
  | zero => exact start.trans w.first
  | succ j ih =>
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F j) _).trans
    have b := ih (by omega) fun t u => between t (by omega)
    have q := (between j (by omega)).trans (w.cost v)
    linarith only [b,q,mul_le_mul_of_nonneg_right (w.speed v) (norm_nonneg D.original)]

theorem normalized (v : i ≤ n)
    (start : ‖F₀ - F 0‖ ≤ exp (C*a 0) * (exp (-4*C*a 0) * D.T 0))
    (between : ∀ j, j < i → ‖F j - F (j+1)‖ ≤ exp (C*a j) * (D.h j * D.M j)) :
    ‖D.original⁻¹ • F₀ - D.original⁻¹ • F i‖ ≤ 2 * exp (-C*a i) := by
  rw [← smul_sub,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr w.nonzero),mul_comm]
  exact w.stop v start between

theorem restriction (v : i ≤ n) {B : ℝ} (c : 0 ≤ B)
    (b : ‖F₀‖ ≤ B * D.T i) : ‖D.original⁻¹ • F₀‖ ≤ B * (2 * exp (2*C*a i)) := by
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr w.nonzero),mul_comm,mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left (w.variation v) c)

end Witness
end Thermal

end Step

#print axioms Step.Thermal.Witness.stop
#print axioms Step.Thermal.Witness.normalized
#print axioms Step.Thermal.Witness.restriction

end YMCS.Torus.WilsonLoop.Time
