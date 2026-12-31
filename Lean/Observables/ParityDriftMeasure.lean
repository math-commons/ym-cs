import ParityDriftClipped
import ParityDualLinear
/-!
# The phase slope under the fixed cut law
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M)
open scoped ContDiff
open Torus.Vacuum.Germ
open Phase
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
local notation "physicalSource" => YMCS.Torus.Vacuum.Slice.Continuation.response
variable {f : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a f)
variable (c : v.Shared) (hu : Propagation.Box u)
    (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
open YMCS.Curvature.Jet Flow Drift

lemma drift_continuous (i : Drift.Index s.l s.M) :
    Continuous (fun Y => Drift.term v.G v.P.t (atSource s.p.s₂ v.P Y) u i) := by
  unfold Drift.term TwoFields.addend
  apply continuous_const.mul
  apply Continuous.mul _ continuous_const
  simp only [YMCS.Occurrence.power,Finsupp.prod]
  apply continuous_finsetProd
  intro j _
  apply Continuous.pow
  cases j
  · simp only [TwoFields.combined,Sum.elim_inl,atSource,Pi.smul_apply,smul_eq_mul]
    fun_prop
  exact continuous_const

include hu

lemma slope_measurable {t : ℝ} (h : |t| ≤ 1) :
    AEStronglyMeasurable (fun Y => mixedSlope v u Y t) (cutLaw s) := by
  let r := fun i : Drift.Index s.l s.M => lo i - 1
  let k := fun i : Drift.Index s.l s.M => hi i = 1 ∧ 0 < lo i
  let f := fun (I : Finset (Drift.Index s.l s.M)) (Y : Modes s.l s.M) =>
    ∑ i ∈ I, graded v.G v.P.t (atSource s.p.s₂ v.P Y) u r k t i
  apply aestronglyMeasurable_of_tendsto_ae (f:=f) atTop
  · intro I
    apply Continuous.aestronglyMeasurable
    apply continuous_finsetSum
    intro i _
    unfold graded
    split
    · exact continuous_const.mul (drift_continuous v u i)
    exact continuous_const
  filter_upwards [cut_ae s] with Y y
  exact (graded_sum hu (v.at_box Y y) r k h).hasSum

theorem slope_dominated :
    MarkLimit (cutLaw s) (fun t Y => mixedSlope v u Y t) (fun Y => mixedSlope v u Y 0) := by
  have small : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one] with t h using by simpa using h
  refine ⟨small.mono fun _ h => slope_measurable v u hu h,
    ⟨∑' i, majorant v.G v.P.t i,?_⟩,?_⟩
  · filter_upwards [small] with t h
    filter_upwards [cut_ae s] with Y y
    exact slope_norm hu (v.at_box Y y) h
  filter_upwards [cut_ae s] with Y y
  exact Drift.slope_limit hu (v.at_box Y y)

#print axioms slope_measurable
#print axioms slope_dominated
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
