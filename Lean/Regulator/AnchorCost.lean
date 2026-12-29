import DualDeletion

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

open Metric

def span (a : Letter l M J) := diam (region q a.val.1 a.val.2)
def points (a : Letter l M J) := (Set.toFinite (region q a.val.1 a.val.2)).toFinset
def base (a : Letter l M J) := a.val.1
def rawPlace (i : Free l M) := locate i.val.1
def gap (x : Free l M) (i : RootIndex l M) :=
  dist (rawPlace x) (locate (home l M i))
def paid (a : Letter l M J) :=
  ‖coeffAt s G a‖ * Real.exp (-(s.r/2) * span q a)

lemma pay_eq (a : Letter l M J) : pay s q a = Real.exp (s.r/2 * span q a) := by
  unfold pay rateOut distanceCost span
  congr 1
  field_simp

lemma rebate_bound (a : Letter l M J) :
    ‖rebate s q a‖ * Real.exp (s.r/2 * span q a) ≤ 1 := by
  rw [← pay_eq]
  exact allowance s q a

lemma input_bound (a : Letter l M J) :
    ‖(input s q G).coeff a‖ ≤ paid s q G a * Real.exp (2*(s.r/2)*span q a) := by
  change ‖(pay s q a:ℂ) * coeffAt s G a‖ ≤ _
  rw [norm_mul,pay_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    paid,mul_assoc,← Real.exp_add,show -(s.r/2)*span q a + 2*(s.r/2)*span q a =
      s.r/2*span q a by ring,mul_comm]

lemma pay_tail (a : Letter l M J) :
    Real.exp (3*(s.r/2)*span q a) * paid s q G a =
    (toll s q a.val.1).val a.val.2 * ‖coeffAt s G a‖ := by
  rw [paid,mul_left_comm,← Real.exp_add,
    show 3*(s.r/2)*span q a + -(s.r/2)*span q a = s.r*span q a by ring,mul_comm]
  rfl

lemma residual_cost {d : ℕ} (h : d = 0 ∨ d = 2) :
    (highRadius s ^ d)⁻¹ ≤ weightLoss s := by
  rcases h with rfl|rfl
  · rw [pow_zero,inv_one,weightLoss]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (le_max_left _ _)
  rw [highRadius,div_pow,inv_div,← Real.exp_nat_mul,weightLoss]
  norm_num
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

end
end YMCS.Torus.Vacuum.Slice.TwoFields
