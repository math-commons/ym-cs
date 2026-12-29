import LogSupports

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}


def weightAt (s : Scale l m H) (d : Label l M) :=
  Real.exp (rateOut s * width d.val.2)

def slackAt (s : Scale l m H) (d : Label l M) := (weightAt s d:ℂ)⁻¹

def weightedInput : YMCS.Vertices.Input (Free l M) (Label l M) Colour.Triple ℂ :=
  { vertices s G with coeff := fun a => (weightAt s a:ℂ) * coefficient s G a }

lemma pay (d : Label l M) :
    ‖slackAt s d‖ * Real.exp (rateOut s * width d.val.2) ≤ 1 := by
  rw [slackAt,norm_inv,Complex.norm_real,Real.norm_eq_abs,weightAt,
    abs_of_pos (Real.exp_pos _),inv_mul_cancel₀ (Real.exp_pos _).ne']

lemma slack_bound (d : Label l M) : ‖slackAt s d‖ ≤ 1 :=
  (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
    (mul_nonneg (rate_pos s).le (show 0 ≤ width d.val.2 from Metric.diam_nonneg)))).trans (pay s d)

theorem weighted_row [LinearOrder (Free l M)] (b : Anchored s C G) (a : Tuning s C P) :
    YMCS.CountableRows.Row (weightedInput s G) P := by
  intro F x
  refine le_trans ?_ ((support_row s b F x).trans a.price)
  have e : (F.filter fun d => x ∈ (weightedInput s G).S d) =
      (F.filter fun d => x ∈ supportAt d.val.2) := by
    ext; simp [weightedInput,vertices]
  simp only [weightedInput,vertices] at e ⊢
  try rw [e]
  apply sum_le_sum
  intro d _
  apply le_of_eq
  simp only [Input.charge,a.radius,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,weightAt,abs_of_pos (Real.exp_pos _),chargeAt]
  ring

theorem weighted_term (P : Parameters) (X : Modes l M) (a : Label l M) :
    slackAt s a * (weightedInput s G).term P X a = (vertices s G).term P X a := by
  have h : (weightAt s a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [Input.term,weightedInput,vertices,Complex.real_smul,slackAt]
  rw [mul_left_comm,inv_mul_cancel_left₀ h]
  rfl


end
end YMCS.Torus.Vacuum.Slice
