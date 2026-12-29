import DepthSource
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
open YMCS.Vertices
open YMCS.MarkedIntegral (Bounded)
open TwoFields
variable {T : Parameters} {s : Scale l 1 1}
    {G G₁ G₂ : JointSource l M} {L₂ : JointLift l M}
    {I J₀ : Type}
open YMCS.Variation.Depth YMCS.PatchLaw
variable {α : ℝ} {U : AngleSlot M → ℝ} {X₀ : Slot l M → ℝ}

def clippedPoint (s : Scale l 1 1) (T : Parameters) (x : Modes l M) :=
  atSource s T (fun i => Input.clip T (x i))

lemma clip_matches [LinearOrder (Free l M)] (s : Scale l 1 1) (T : Parameters)
    (x : Modes l M) : atSource s T (keep T univ x) = clippedPoint s T x := by
  unfold clippedPoint
  apply congrArg
  funext i
  simp only [keep,mem_univ,if_true]

lemma clip_bound (a : Tuning s K T) (x : Modes l M) :
    ‖clippedPoint s T x‖ ≤ 1/2 := by
  refine strict_source a _ fun i => ?_
  rw [Input.clip]
  split
  · assumption
  · rw [norm_zero]; exact (div_pos (T.tp.trans_le T.td) T.tp).le

lemma clip_same {P : Parameters} (s : Scale l 1 1) (a : T.δ = P.δ) (b : T.t = P.t)
    (x : Modes l M) : clippedPoint s T x = clippedPoint s P x := by
  simp only [clippedPoint,atSource,Input.clip,a,b]

def cutMeasure (T : Parameters) (l : ℕ+) (M : Shape) : Measure (Modes l M) :=
  YMCS.Conditioned.product volume (T.δ/T.t)

lemma cut_prob (T : Parameters) (l : ℕ+) (M : Shape) :
    IsProbabilityMeasure (cutMeasure T l M) := by
  letI := YMCS.Conditioned.prob (volume : Measure Colour.Triple)
    (div_pos (T.tp.trans_le T.td) T.tp)
  unfold cutMeasure YMCS.Conditioned.product
  infer_instance

def cutExp (s : Scale l 1 1) (T : Parameters) (G : JointSource l M)
    (u : AngleSlot M → ℝ) (x : Modes l M) :=
  Complex.exp (evaluateReal (sourceSeries G T.t) (Sum.elim (clippedPoint s T x) u))

lemma cut_as_exp [LinearOrder (Free l M)] (a : Tuning s K T) (hu : Propagation.Box U)
    (G : JointSource l M) (x : Modes l M) :
    cutExp s T G U x = Complex.exp
      (onCut T s a (Conversion.coord (unitPoint U hu)) (fun _ => (unitPoint U hu).le _) G x) := by
  have hx := atSource_small s T _ (kept T univ x) a
  rw [cutExp,← clip_matches,source_read _ _ hu hx]
  rfl

lemma cut_integrable [LinearOrder (Free l M)] (a : Tuning s K T) (hu : Propagation.Box U)
    (G : JointSource l M) : Integrable (cutExp s T G U) (cutMeasure T l M) := by
  letI := cut_prob T l M
  have h := YMCS.MarkedIntegral.times
    (integrable_const (μ := cutMeasure T l M) (1:ℂ)) (YMCS.MarkedIntegral.weight
      (cut_bound T s a (Conversion.coord (unitPoint U hu)) (fun _ => (unitPoint U hu).le _) G) 1)
  have e := funext (cut_as_exp a hu G)
  rw [e]
  simpa only [one_mul] using h

lemma cut_identity [LinearOrder (Free l M)] (a : TwoFields.Coarse.Ready s K T)
    (h : Anchors s (TwoFields.corners l M) K G)
    (hu : Propagation.Box U) :
    mixIntegral s T G U hu = ∫ x, cutExp s T G U x ∂cutMeasure T l M := by
  unfold mixIntegral
  rw [TwoFields.Coarse.read s _ _ h a (Conversion.coord (unitPoint U hu))
    (fun _ => (unitPoint U hu).le _)]
  exact integral_congr_ae (Eventually.of_forall fun x => (cut_as_exp a.toTuning hu G x).symm)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
