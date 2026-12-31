import ParityTraceHistory
/-!
# Low-field derivative of the two retained high expansions for the connected field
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

variable (v₀ : (v.w.old v.d).Resolution)


def prefixProbe (x : ℝ) :=
  Probe.second (fun t => v₀.passedAt 4 (t • u)) x +
  Probe.second (fun t => v₀.directAt 6 (t • u)) x

def exactProbe (x : ℝ) :=
  Probe.second (fun t => v.generated none (expPoint p.t (t • u))) x

include ht in
theorem probe_exact :
    Tendsto (v.exactProbe u) (𝓝[≠] 0)
      (𝓝 (Retained.jet (v.generated none) (coarse (v.w.step v.d) u))) := by
  let s := v.w.step v.d
  let A := coarse s u
  have c := Clover.path_tangent A
  have t := (has_gate s.move).pos
  have n := Frame.read_insertion (D:=v.last) none t v.w.floor c
  have h₀ := Frame.read_insertion (D:=v.first) none t v.w.start (v.accepted_move ht c)
  obtain ⟨w,p⟩ := v.insertion_near none
  have d := probe_germ (p.comp_tendsto (identity_limit c))
  simp only [Function.comp_def,probe_const] at d
  have h := (n.congr' d).sub h₀
  rw [v.insertion_step none ht A,add_sub_cancel_left] at h
  refine h.congr (fun x => Probe.second_sub.trans ?_)
  exact congrArg (fun w : ℝ → Field s.M =>
      Probe.second (fun t => v.generated none (w t)) x) (funext (coarse_path s u))

private lemma probe_add (f g : ℝ → ℂ) (x : ℝ) :
    Probe.second (fun t => f t + g t) x = Probe.second f x + Probe.second g x := by
  unfold Probe.second
  ring

theorem probe_algebra (x : ℝ) :
    let s := v.w.step v.d
    let o := v.w.old v.d
    v.exactProbe u x - v.prefixProbe u v₀ x =
      (Probe.second (fun t => meanChange s (o.field 0) (expPoint p.t (t • u))) x -
        Probe.second (fun t => v₀.passedAt 4 (t • u)) x) +
      (Probe.second (fun t => s.covariance (expPoint p.t (t • u))) x -
        Probe.second (fun t => v₀.directAt 6 (t • u)) x) := by
  dsimp only
  have h (V : Field v.w.M) :
      v.generated none V = meanChange (v.w.step v.d) ((v.w.old v.d).field 0) V +
        (v.w.step v.d).covariance V := by
    exact add_sub_right_comm _ _ _
  simp only [exactProbe,prefixProbe,h]
  rw [probe_add]
  exact add_sub_add_comm _ _ _ _

#print axioms probe_exact
#print axioms probe_algebra
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
