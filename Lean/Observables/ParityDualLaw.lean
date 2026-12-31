import ParityDualMeasure
import ParityDualCross
import ParityDualClip
/-!
# The leading covariance under the original cutoff on physical high modes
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
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)
    {m : Fields (Cells.fine s.l s.M) → ℝ} (b : ReferenceLead (s.φ i) m α)
open YMCS.Curvature.Jet
open Torus.ParityClover.Flow
local notation "jcov" => YMCS.Curvature.Jet.covariance

theorem cut_prob (s : PairStep 1) : IsProbabilityMeasure (cutLaw s) := by
  letI := YMCS.Conditioned.prob (volume : Measure Colour.Triple) (div_pos s.p.room.scale s.pos)
  unfold cutLaw YMCS.Conditioned.product
  infer_instance

theorem cut_ae (s : PairStep 1) :
    ∀ᵐ Y ∂cutLaw s, Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε) := by
  let ν := YMCS.Conditioned.law (volume : Measure Colour.Triple) (s.p.ε/s.ε)
  letI : IsProbabilityMeasure ν := YMCS.Conditioned.prob _ (div_pos s.p.room.scale s.pos)
  change ∀ᵐ Y ∂cutLaw s, ∀ j, Y j ∈ Metric.closedBall 0 (s.p.ε/s.ε)
  rw [ae_all_iff]
  intro j
  simp only [Metric.mem_closedBall,dist_zero_right]
  exact (measurePreserving_eval (fun _ : Free s.l s.M => ν)
    j).quasiMeasurePreserving.ae (law_ae volume _)

def linearHigh (Y : Modes s.l s.M) :=
  Torus.WilsonLoop.Marked.piece s.p.s₂ s.ε (atLow u) (v.D i) 1 Y

lemma high_eq :
    YMCS.Curvature.Jet.Response.Y v.probes v.P BoundMarks.tag
      (Resolution.hereFactors s u) v.spare i 1 =
        fun Z => linearHigh v u i (BoundMarks.highClip v.P Z) := by
  funext Z
  unfold Resolution.probes Resolution.hereFactors
  rw [BoundMarks.background_mark,v.temp]
  rfl

theorem tangent_law :
    v.tangentCovariance u =
      jcov (cutLaw s) (linearHigh v u 0) (linearHigh v u 1) := by
  rw [Resolution.tangentCovariance,high_eq,high_eq]
  refine (clip_covariance (n:=2) v.P (linearHigh v u 0) (linearHigh v u 1)).trans ?_
  simp only [YMCS.Curvature.Jet.gaussian,v.width,v.temp,cutLaw]

#print axioms cut_prob
#print axioms cut_ae
#print axioms tangent_law
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
