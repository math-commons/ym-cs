import ParitySchurRead
import JetStationaryChain
import WSignalMotion
import OrbitRated
/-!
# The recorded real reference has the classical center germ

The chart extension can pick a gauge representative. Gauge invariance
allows us to differentiate the accepted center itself.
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

theorem near_chart (g : Gate p.t) :
    ∀ᶠ U in 𝓝 (1 : Field N), InPatch p U := by
  have near : ∀ᶠ U in 𝓝 (1:Field N), ‖YMCS.Ward.Link.angular (p.t/2) U‖ ≤ p.c :=
    ((angle_tends (half_pos g.pos)).norm.eventually
      (ge_mem_nhds (by simpa using p.room.live)))
  filter_upwards [near, exp_recovers g] with U z y using ⟨_,z,y⟩

namespace Passage
variable (v : Passage r X z ρ) (a : Reference v.first) (j : Fin 2)

theorem near_reference :
    ∀ᶠ U in 𝓝 (1 : Field v.w.M),
      v.w.reference v.d a j U = a.φ j (v.w.E.center U) := by
  filter_upwards [near_chart (p:=p) (has_gate (v.w.step v.d).move)] with U e
  rw [Layer.reference,extend_on (v.w.compatible v.d a j) e]
  obtain ⟨u,b,rfl⟩ := e
  exact v.w.edge.center.read (a.regular j).2 b

theorem accepted_move (ht : 0 < τ) {V : ℝ → Field v.w.M} {x : Fields v.w.M}
    (f : atIdentity V (vel (asSpace x))) :
    atIdentity (fun s => v.w.E.center (V s)) (vel (asSpace (lowLift v.w.D x))) := by
  obtain ⟨_,old⟩ := v.w.edge.solved
  exact Torus.WilsonLoop.Marked.Ball.Slot.Signal.center_move (v.w.step v.d).move f old ht

#print axioms near_chart
#print axioms near_reference
#print axioms accepted_move
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
