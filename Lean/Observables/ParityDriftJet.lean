import ParityDriftCut
/-!
# Reading and scaling the quadratic jet of a generated mark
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
open Phase YMCS.Curvature.Jet.Response
variable (a : Reference v.first) (m : v.first.Response)
    (b : Paired a m α) (y : RealBond v.first)
    (q : (v.w.splitTests v.d a y).Terms) (shared : q.Shared)
    (F : Account v.first) (tracks : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)
open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution


include ht

theorem generated_limit (A : v.last.Tangent) :
    Tendsto (Probe.second (fun t => v.generated (some i) (Wilson.path A t))) (𝓝[≠] 0)
      (𝓝 (Retained.jet (v.generated (some i)) A)) := by
  have c := Clover.path_tangent A
  have t := (has_gate (v.w.step v.d).move).pos
  have n := Frame.read_insertion (D:=v.last) (some i) t v.w.floor c
  have m := Frame.read_insertion (D:=v.first) (some i) t v.w.start (v.accepted_move ht c)
  obtain ⟨w,p⟩ := v.insertion_near (some i)
  have d := probe_germ (p.comp_tendsto (identity_limit c))
  simp only [Function.comp_def,probe_const] at d
  have h := (n.congr' d).sub m
  rw [v.insertion_step (some i) ht A,add_sub_cancel_left] at h
  exact h.congr fun _ => Probe.second_sub

theorem generated_scale (A : v.last.Tangent) (t : ℝ) :
    Retained.jet (v.generated (some i)) (t • A) = (t:ℂ)^2 * Retained.jet (v.generated (some i)) A := by
  have n := (has_gate (v.w.step v.d).move).pos
  have y := jet_scale (p:=p) (v.d.regular i).2 n
    ((v.d.marks i).here (r.threshold_floor.trans v.w.start)) (lowLift v.w.D A) t
  have z := jet_scale (p:=p) (v.e.regular i).2 n
    ((v.e.marks i).here (r.threshold_floor.trans v.w.floor)) A t
  have h : lowLift v.w.D (t • A) = t • lowLift v.w.D A :=
    map_smul (YMCS.Curvature.Block.Route.lowMap v.w.D) t A
  have a := v.insertion_step (some i) ht A
  have b := v.insertion_step (some i) ht (t • A)
  rw [h] at b
  have e := z
  change Retained.jet (v.last.insertion (some i)) _ = (t:ℂ)^2 *
    Retained.jet (v.last.insertion (some i)) _ at e
  erw [b,a,mul_add] at e
  exact add_left_cancel ((congrArg (· + Retained.jet (v.generated (some i)) (t • A)) y.symm).trans e)

#print axioms generated_limit
#print axioms generated_scale
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
