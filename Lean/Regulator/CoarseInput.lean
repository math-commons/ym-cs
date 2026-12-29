import CoarseMetric

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

namespace Coarse

open Real
def taxed (a : Letter l M J) := exp (rateOut s * size q a)
def multiplier (a : Letter l M J) := (taxed s q a:ℂ)⁻¹
def weighted := { input s q G with coeff := fun a => (taxed s q a:ℂ) * coeffAt s G a }
def nominal (a : Letter l M J) := ‖coeffAt s G a‖ * exp (-(rateOut s) * size q a)
def extra := exp (2 * rateOut s * 6)

lemma physical_input : OutputRow.Physical (weighted s q G) := physical s q G
lemma reduction (a : Letter l M J) :
    ‖multiplier s q a‖ * exp (rateOut s * size q a) ≤ 1 := by
  rw [multiplier,taxed,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),inv_mul_cancel₀ (exp_pos _).ne']

lemma charge (a : Letter l M J) :
    ‖(weighted s q G).coeff a‖ ≤ nominal s q G a * exp (2*rateOut s*size q a) := by
  change ‖(exp _:ℂ) * coeffAt s G a‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    nominal,mul_assoc,← exp_add,show -rateOut s * size q a + 2*rateOut s*size q a =
      rateOut s * size q a by ring,mul_comm]

theorem cost_eq (P : Parameters) (a : Letter l M J) :
    anchorWeight (weighted s q G) P (rateOut s) (nominal s q G) (size q) a =
    extra s * anchorWeight (input s q G) P (s.r/2) (paid s q G) (span q) a := by
  have e : rateOut s * distanceCost q a = s.r/2 * span q a :=
    Real.exp_injective (pay_eq s q a)
  have f : exp (3*rateOut s*size q a) * nominal s q G a =
      extra s * (exp (3*(s.r/2)*span q a) * paid s q G a) := by
    unfold nominal extra paid size
    simp only [mul_left_comm (exp _) ‖_‖,← exp_add]
    congr 2
    linarith
  rw [anchorWeight,anchorWeight,f,mul_assoc (extra s),mul_div_assoc]
  rfl

theorem neutral (P : Parameters) (X : Modes l M) (a : Letter l M J) :
    multiplier s q a * (weighted s q G).term P X a =
    rebate s q a * (input s q G).term P X a := by
  have n : (taxed s q a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have v : (pay s q a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  simp only [Input.term,weighted,input,Complex.real_smul,multiplier,rebate]
  rw [mul_left_comm,inv_mul_cancel_left₀ n,mul_left_comm (pay s q a:ℂ)⁻¹,
    inv_mul_cancel_left₀ v]
  rfl

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
