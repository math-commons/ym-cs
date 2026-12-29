import LevelQuantityUnit
/-!
# Multiplicative estimates in additive logarithmic units
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
open scoped Ring
variable [Fintype ι] [Fintype α] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P Q : ℂ} {B C : ℝ}
def Within (B : ℝ) (P : ℂ) := Real.exp (-B) ≤ ‖P‖ ∧ ‖P‖ ≤ Real.exp B

lemma Within.nz (a : Within B P) : P ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le a.1)

lemma Within.weaken (a : Within B P) (e : B ≤ C) : Within C P :=
  ⟨(Real.exp_le_exp.mpr (neg_le_neg e)).trans a.1,a.2.trans (Real.exp_le_exp.mpr e)⟩

lemma Within.const (e : ‖P‖ ≤ B) : Within B (Complex.exp P) := by
  rw [Within,Complex.norm_exp,Real.exp_le_exp,Real.exp_le_exp]
  exact abs_le.mp ((Complex.abs_re_le_norm _).trans e)

theorem Within.multiply (a : Within B P) (b : Within C Q) : Within (B+C) (P*Q) := by
  rw [Within,norm_mul,neg_add,Real.exp_add,Real.exp_add]
  exact ⟨mul_le_mul a.1 b.1 (Real.exp_pos _).le (norm_nonneg _),
    mul_le_mul a.2 b.2 (norm_nonneg _) (Real.exp_pos _).le⟩

theorem Within.grow (a : Within B Q)
    (v : Real.exp (-2) * ‖Q‖ ≤ ‖P‖ ∧ ‖P‖ ≤ Real.exp 2 * ‖Q‖) : Within (2+B) P := by
  rw [Within,neg_add,Real.exp_add,Real.exp_add]
  exact ⟨(mul_le_mul_of_nonneg_left a.1 (Real.exp_pos _).le).trans v.1,
    v.2.trans (mul_le_mul_of_nonneg_left a.2 (Real.exp_pos _).le)⟩

#print axioms Within.grow
#print axioms Within.multiply

end Quantity

end YMCS.Level.PureGuard
