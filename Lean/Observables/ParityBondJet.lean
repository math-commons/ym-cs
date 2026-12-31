import ParityCrossWhole
import ParityReferenceStart
/-!
# Exact transport of the real pair coefficient across the accepted center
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
variable (a : Reference v.first) (y : RealBond v.first) (A : v.last.Tangent)

theorem ref_near :
    ∀ᶠ U in 𝓝 (1 : Field v.w.M),
      v.w.refBond v.d a y U = y.ψ (v.w.E.center U) + ((v.crossing a U).re:ℂ) -
        v.w.added v.d a y 1 := by
  filter_upwards [near_chart (p:=p) (has_gate (v.w.step v.d).move)] with U h
  rw [v.w.bond_read v.d a y h,Layer.added]
  obtain ⟨u,b,rfl⟩ := h
  rw [v.w.edge.center.read y.valid.2 b]
  rfl

private theorem second_mixed (f g : ℝ → ℂ) (b : ℂ) (t : ℝ) :
    Probe.second (fun r => f r + ((g r).re:ℂ) - b) t =
      Probe.second f t + ((Probe.second g t).re:ℂ) := by
  rw [← symmetric_second]
  unfold Probe.second
  ring

include ht in
theorem ref_jet :
    Retained.jet (v.w.refBond v.d a y) A =
      Retained.jet y.ψ (lowLift v.w.D A) + ((Retained.jet (v.crossing a) A).re:ℂ) := by
  have t := (has_gate (v.w.step v.d).move).pos
  have c := Clover.path_tangent A
  have one := jet_read (p:=p) y.valid.2 t (y.size.here (r.threshold_floor.trans v.w.start))
    (v.accepted_move ht c)
  obtain ⟨x,B,g,k⟩ := v.crossing_rated a
  have two := jet_read (p:=p) g t k c
  have h := one.add ((Complex.continuous_ofReal.tendsto _).comp
    ((Complex.continuous_re.tendsto _).comp two))
  apply Tendsto.limUnder_eq
  refine h.congr' ?_
  have d := (identity_limit c).eventually (v.ref_near a y)
  have e : (fun r => v.w.refBond v.d a y (Wilson.path A r)) =ᶠ[𝓝 0]
      fun r => y.ψ (v.w.E.center (Wilson.path A r)) +
        ((v.crossing a (Wilson.path A r)).re:ℂ) - v.w.added v.d a y 1 := d
  filter_upwards [probe_germ e] with r b
  rw [b,second_mixed]
  rfl

#print axioms ref_near
#print axioms ref_jet
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
