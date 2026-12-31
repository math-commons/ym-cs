import ParityCrossChart
/-!
# One homogeneous remainder for all velocities at a fixed physical cut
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
open ScoreRows.Propagation Retained
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open YMCS.Degrees
variable (a : Reference v.first) (m : v.first.Response)
    (q : Resolution ((v.w.step v.d).otherCarry
      ((v.w.rawPair v.d a).fixed 0) ((v.w.rawPair v.d a).fixed 1)))
    (b : Paired a m α)
open YMCS.SeriesGradient

local instance wholeMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance wholeBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

include b in
theorem scale_pair (A : v.last.Tangent) (r : ℝ) :
    v.newPair T ht m (r • A) = r^2 * v.newPair T ht m A := by
  let K := (v.edgeOf ht (v.form T)).K
  have k : QuadraticPart (K.pair m.X m.Y) :=
    quadratic_cov (YMCS.Curvature.Block.Route.lowMap v.w.D)
      (YMCS.Curvature.Block.Route.highMap (v.form T))
      m.x b.left.quadratic m.y b.right.quadratic
  exact k.scale (K.poly_pair m.x m.y) A r

theorem crossing_rated : ∃ (x : Site v.w.M) (B : ℝ),
    GaugeFixed (v.crossing a) ∧ Rated p x (v.crossing a) B := by
  let s := (v.w.step v.d).other ((v.w.rawPair v.d a).fixed 0) ((v.w.rawPair v.d a).fixed 1)
  have e : v.crossing a = s.covariance := s.cross_eq.symm
  rw [e]
  exact ⟨s.home,s.birthCost,s.covariance_regular.2,s.covariance_rated⟩

include b q in
theorem crossing_jet :
    ∃ F : Series (AngleSlot v.w.M), PairRemainder (v.w.step v.d) F ∧
      ∀ A : v.last.Tangent, Retained.jet (v.crossing a) A =
        ((α^2 * (Ball.factor v.radius * v.newPair T ht m A):ℝ):ℂ) +
          evaluateReal F (Retained.direction p.t A) := by
  obtain ⟨F,h,e⟩ := v.pair_correction T ht a m q b
  obtain ⟨x,B,g,k⟩ := v.crossing_rated a
  have t := (has_gate (v.w.step v.d).move).pos
  refine ⟨F,h,extend_coarse (v.w.step v.d) (v.crossing a)
    (fun A => α^2 * (Ball.factor v.radius * v.newPair T ht m A)) F h.1
    (jet_scale (p:=p) g t k) ?_ e⟩
  intro A r
  erw [v.scale_pair T ht a m b A r]
  ring

#print axioms scale_pair
#print axioms crossing_rated
#print axioms crossing_jet
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
