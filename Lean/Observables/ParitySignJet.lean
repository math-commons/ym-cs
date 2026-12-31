import ParitySignDegree
import ParityLiftNoise
/-!
# The actual real-pair defect is a quadratic polynomial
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
open Retained Torus.WilsonLoop.Marked YMCS.SeriesGradient

def directionMap (t : ℝ) (i : AngleSlot N) : Fields N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => Retained.direction t A i
    map_add' := by intro A B; simp [Retained.direction,asSpace,mul_add]
    map_smul' := by intro r A; simp [Retained.direction,asSpace]; ring }

theorem quad_jet {f : Field N → ℂ} {x : Site N} {B : ℝ}
    (live : 0 < p.t) (g : GaugeFixed f) (a : Rated p x f B) :
    QuadPoly (fun A => (Retained.jet f A).re) := by
  obtain ⟨b,F,_,d⟩ := a
  simp_rw [jet_eq live p.room.live (chart_small p).le g d]
  exact QuadPoly.degree F (directionMap p.t)

namespace Passage
variable (v : Passage r X z ρ) (m : v.first.Response)
    (y : RealBond v.first) (e : m.Quadratic)

include e in
theorem gap_poly (α : ℝ) :
    QuadPoly (pairGap y m α) := by
  have t := (has_gate (v.w.step v.d).move).pos
  have b := quad_jet (p:=p) t y.valid.2 (y.size.here (r.threshold_floor.trans v.w.start))
  have a : QuadPoly m.XY := ⟨m.xy,e.xy⟩
  have k : QuadPoly (fun _ : v.first.Tangent => m.XY 0) :=
    ⟨.const _,by intro x y; ring⟩
  exact b.sub ((a.sub k).scale (α^2))

include e in
theorem gap_high_poly (α : ℝ) (T : v.Core) :
    QuadPoly (fun z : Space2 l v.w.M => pairGap y m α (v.high T z.ofLp)) := by
  have b := (v.gap_poly m y e α).pull (YMCS.Curvature.Block.Route.highMap (v.form T))
  have d (z : Space2 l v.w.M) : v.high T z.ofLp =
      YMCS.Curvature.Block.Route.highMap (v.form T) z := v.high_match T z.ofLp
  simp_rw [d]
  exact b

#print axioms quad_jet
#print axioms gap_poly
#print axioms gap_high_poly
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
