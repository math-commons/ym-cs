import LoopMarkedDirectRows
/-!
# A single stationary source, including signs and sites, on the terminal chart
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

open YMCS.Ward.Curvature
open ScoreRows.Propagation
variable {p : Setup l τ k} {q H : ℝ} {P : Shape} {d : ℕ}
    {T : Field M → Field N} {a : Site N → Site M}
    {F : Field P → Field M} {u : Site M → Site P}

variable {Y : Field M → Field (subGrid l M d)}
    {W : Field (subGrid l M d) → Field (subGrid l M (d+1))}

open ScoreRows.Propagation.Assembly Conversion
variable {X : Atlas l M} {V : Views l M}
    (h : ExactAtlas p d H Y X V)
    {C₀ : Chart M p.t p.c}
    (x : Site (subGrid l M d)) (j : Dir)
    (val : C₀.value = (bond x j).hol ∘ Y)

include h val in
lemma ExactAtlas.reads_bond :
    ReadsBond C₀ x j (fun c => X d c (edge x j).1 (edge x j).2) := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : AngleSlot M → ℝ) p.room.live] with u hu
  have b : ‖u‖ ≤ p.c := by simpa using hu
  have r : InPatch p (expPoint p.t u) := ⟨u,b,rfl⟩
  refine ⟨V d (expPoint p.t u),unit_box ((h.reads.box _ r).trans (chart_small p).le),?_,?_⟩
  · rw [val,Function.comp_apply,← h.fits _ r]
    rfl
  intro c
  exact h.reads.entries c (edge x j).1 (edge x j).2 u b (unit_box (b.trans (chart_small p).le))

lemma interval_positive (p : Setup l τ k) (H : ℝ) : 0 < intervalBound p H :=
  mul_pos (Real.exp_pos _) (unitFee_pos p)

def stationaryFee (p : Setup l τ k) (H : ℝ) :=
  Real.exp 3 * ((Real.exp (2*p.t)-1) * intervalBound p H)

include h val in
lemma ExactAtlas.price (slow : p.s₂.r ≤ 1) (a c : Color) :
    cost (siteCost p.s₂.r p.s₂.disk.data.pos.le (parent (dilation l d) M (edge x j).1))
      (C₀.source a c) ≤ reduced l (stationaryFee p H) d := by
  let e := edge x j
  have u (z : Axis) := (h.bill z e.1 e.2).trans (min_le_left ..)
  have y (z : Axis) := (h.bill z e.1 e.2).trans (min_le_right ..)
  have z := interval_positive p H
  have b := ReadsBond.price p.room.live (markCorner (dilation l d) M) p.s₂.disk.data.pos.le
    (inUnits l d e.1) (div_nonneg z.le (by positivity : (0:ℝ) ≤ (l.val:ℝ)^d))
    x j a c (h.reads_bond x j val) u p.pos.le y
  have m : moveFactor p ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
  refine (shiftCost (dilation l d) (locate ∘ AnalyticHistory.tail)
    p.s₂.disk.data.pos.le e.1 (C₀.source a c)).trans
    ((mul_le_mul m b (SpatialCost.nonneg _ _) (Real.exp_pos 3).le).trans ?_)
  rw [reduced,stationaryFee]
  apply le_of_eq
  ring

#print axioms ExactAtlas.reads_bond
#print axioms interval_positive
#print axioms ExactAtlas.price
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
