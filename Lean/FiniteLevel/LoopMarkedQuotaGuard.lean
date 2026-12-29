import LoopMarkedGuarded
/-!
# Reserving the full direct interval price after the angular parameters are known
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

variable {H₂ ξ₀ B₀ : ℝ} {m H : ℝ} {s : Scale l m H} {p : Setup l τ k}

def directBill (l : ℕ+) (H₁ H₂ r t : ℝ) :=
  let y := height t H₁ H₂
  let face := Real.exp (r*(2*3))*(t⁻¹*128+t⁻¹*128)
  let bare := Real.exp (r*(2*3))*128
  let unit := max 1 (max face (Real.exp r * bare + bare))
  let ward := max 1 (YMCS.Ward.Path.price r 1 * (1+((2+2*Real.exp r)+face)))
  let rate := (((Real.sqrt l.val)^5+y) * unit)*ward
  let inc := (y+rate) + Real.exp (r*3) * (1+y+rate)
  Real.exp 3 * ((Real.exp (2*t)-1) * (Real.exp (inc*(1-(1/2:ℝ))⁻¹) * unit))

theorem budget_formula (p : Setup l τ k) (H₁ H₂ : ℝ) :
    budget p H₁ H₂ = directBill l H₁ H₂ p.s₂.r p.t := rfl

def needed (l : ℕ+) (B₀ w₁ r : ℝ) :=
  max (8*Real.exp 8*w₁) (8*(3*B₀*w₁*siteFee l ((r/2)*l.val)))

def tolerance (w₁ : ℝ) := Real.sqrt (Real.exp 16 / max 1 w₁)

theorem tolerance_pos (w₁ : ℝ) : 0 < tolerance w₁ :=
  Real.sqrt_pos_of_pos (div_pos (Real.exp_pos _) (zero_lt_one.trans_le (le_max_left _ _)))

lemma cover_from_guard (w₁ : ℝ) (g : scaleHigh s ≤ tolerance w₁) :
    w₁ ≤ quota s := by
  have p := positive_high s
  have h := zero_lt_one.trans_le (le_max_left (1:ℝ) w₁)
  have e := (Real.le_sqrt p.le (div_nonneg (Real.exp_pos _).le h.le)).mp g
  refine (le_max_right 1 w₁).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_max_right 1 ((scaleHigh s)^2)⁻¹) (Real.exp_pos 16).le))
  rw [← div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos p),mul_comm]
  exact (le_div_iff₀ h).mp e

def guardBudget (l : ℕ+) (B₀ H₁ H₂ r t : ℝ) :=
  tolerance (needed l B₀ (directBill l H₁ H₂ r t) r)

theorem funds_of_guard (g : scaleHigh p.s₂ ≤ guardBudget l B₀ H₁ H₂ p.s₂.r p.t)
    (a : 0 ≤ B₀) (d : 2 ≤ l.val) (r : p.s₂.r ≤ 1/12) :
    Envelope p.s₂ (rateOut p.s₂) B₀ (budget p H₁ H₂) := by
  unfold guardBudget at g
  rw [← budget_formula p] at g
  obtain ⟨y,w⟩ := max_le_iff.mp (cover_from_guard _ g)
  refine ⟨d,?_,le_rfl,rate_pos _,a,?_,?_,?_⟩
  · rw [rateOut,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  · have p₀ := p.pos
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (interval_positive _ _).le)
  · rw [tariff,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀
      (zero_lt_one.trans_le quota_one),one_mul]
    linarith only [y]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm]
  exact w

#print axioms budget_formula
#print axioms tolerance_pos
#print axioms cover_from_guard
#print axioms funds_of_guard
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
