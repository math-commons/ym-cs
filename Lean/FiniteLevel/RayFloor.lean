import RayIdentity
/-!
# Adding a small positive floor has an explicit cost independent of the minimum density
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Variance
variable [MeasurableSpace X] [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {w p : X → ℝ}

lemma radial_le (cw : Continuous w) (cp : Continuous p) (h : ∀ x, 0 < w x)
    (a : ∀ x, 0 ≤ p x) (d : ∀ x, p x ≤ w x) :
    radial μ w p ≤ ((∫ x, w x ∂μ) - ∫ x, p x ∂μ) * ∫ x, p x ∂μ := by
  rw [radial,sub_mul,← sq]
  apply sub_le_sub _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun x => (h x).le)
  have c : Continuous (fun x => p x ^ 2 / w x) :=
    (cp.pow 2).div cw fun x => (h x).ne'
  refine integral_mono (continuous_int c) (continuous_int cp) (fun x => ?_)
  change p x ^ 2 / w x ≤ p x
  rw [div_le_iff₀ (h x),sq]
  exact mul_le_mul_of_nonneg_left (d x) (a x)

theorem radial_floor (cp : Continuous p) (a : ∀ x, 0 ≤ p x) {ε : ℝ} (e : 0 < ε) :
    radial μ (fun x => p x + ε) p ≤
      (μ.real Set.univ * ε) * (∫ x, p x ∂μ) := by
  have cw : Continuous (fun x => p x + ε) := cp.add continuous_const
  apply (radial_le cw cp (fun x => add_pos_of_nonneg_of_pos (a x) e) a
    (fun _ => le_add_of_nonneg_right e.le)).trans_eq
  rw [integral_add (continuous_int cp) (integrable_const ε),integral_const,smul_eq_mul,
    add_sub_cancel_left]

end Variance

#print axioms Variance.radial_le
#print axioms Variance.radial_floor

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
