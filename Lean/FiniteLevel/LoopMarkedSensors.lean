import LoopMarkedPure
/-!
# Link, face and covariant difference transfer rows in the retained gauge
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

open Germ
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {p : Setup l τ k}
    {i : ℕ} {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {G : Dens (fine l M)} {E : Branch l M β τ (candidate i p.t β A G)}
    {ε σ : ℝ} {J : Field (fine l M) → ℂ} {hσ : 0 ≤ σ}
    {W : Comparison.Window l M}
    (move : Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E W)
    (channel : Channel p.s₂ B E J p.c ε p.ε ξ Z μ₁ H₁ hσ)
    (z : SingleChart p.t)
    {D : AnglesAt l M}
    (stage : Stage M (fine l M) p.t p.c D)

open YMCS.Ward.Curvature
variable {H₂ : ℝ}

def height (t H₁ H₂ : ℝ) := max H₁ (1 + 2/t * H₂)

structure Funds (p : Setup l τ k) (Z μ₁ H₂ : ℝ) : Prop where
  clear : Clear l τ Z μ₁ p.s₂.r p.t
  odd : Odd l.val
  big : 32 ≤ l.val
  chart : SingleChart p.t
  narrow : Narrow l p.t
  rate : p.s₂.r ≤ μ₁
  slow : p.s₂.r ≤ 1
  price : 0 ≤ Z
  funds : (2*First.reserve (chartFee Z)^5)^2 ≤ (l.val:ℝ)
  paid : 0 ≤ H₂
  face : ∃ μ, p.s₂.r ≤ μ ∧ AllFaces τ μ H₂
  diff : ∃ μ D, Rates p μ D

variable (room : Funds p Z μ₁ H₂)

include room in
lemma Funds.high (H₁ : ℝ) : 1 ≤ height p.t H₁ H₂ :=
  (le_add_of_nonneg_right (mul_nonneg (div_nonneg zero_le_two p.pos.le)
    room.paid)).trans (le_max_right _ _)

include room in
lemma Funds.afford (H₁ : ℝ) :
    Allow p (chartFee Z/l.val) (height p.t H₁ H₂) (First.reserve (chartFee Z)) := by
  have g := room.price
  exact First.funds p (by unfold chartFee; positivity) room.slow room.funds
    (zero_le_one.trans (room.high H₁))

include room channel in
theorem Channel.sensors (o : Sensor (fine l M)) :
    RowAt p (samples p (through p channel.D)) (parent l M o.base) o
      (height p.t H₁ H₂) := by
  obtain ⟨μ,d,m⟩ := room.diff
  obtain ⟨μ₀,t,f⟩ := room.face
  have h : 3 ≤ l.val := le_trans (by decide) room.big
  have g : 1 < Real.sqrt (l.val:ℝ) :=
    (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow];exact_mod_cast (by omega : 1 < l.val))
  have a := aligned_of_rep channel.rep
  have r := priced_two g a (channel.links p room.rate) (f room.odd h channel.built B p t)
  rw [through_derivative room.chart,channel.linear]
  cases o with
  | link x i k => exact r.1 x i k
  | face x i j k => exact r.2 x i j k
  | delta x i j b c u =>
    exact delta_row p m.rate a (m.uniform _ _ _ _ _ channel.built B)
      m.small x i j b c u (room.high H₁)

#print axioms Funds.high
#print axioms Funds.afford
#print axioms Channel.sensors
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
