import ParityPolarState
import ParityReentryDifference
/-!
# The full Gaussian comparison stays quadratic along the clover history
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

theorem quadratic_wilson : QuadraticPart (Wilson.quadratic N) := by
  intro A B
  simp only [Wilson.quadratic,map_add,map_sub,map_zero,_root_.add_apply,_root_.sub_apply]
  ring

theorem quadratic_state (x : Fin 2 → Site N) : (Grid.state x).Quadratic :=
  ResponseState.quadratic_start _ quadratic_wilson _ (quadratic_clover _ _) _
    (quadratic_clover _ _)

theorem Frame.transfer_quadratic {f g : Frame r X z} (e : f = g) (u : g.Response) :
    (Frame.transfer e u).Quadratic ↔ u.Quadratic := by subst g; rfl

local instance polarMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance polarBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

theorem Linked.quadratic_step (t : Linked r X ρ initial h) (ht : 0 < τ)
    (q : t.Readings) (i : Fin (h.n+1)) (u : (t.edge i).first.Response) (e : u.Quadratic) :
    (u.advance (t.kernel ht q i)).Quadratic :=
  e.advance (YMCS.Curvature.Block.Route.lowMap (t.edge i).w.D)
    (YMCS.Curvature.Block.Route.highMap ((t.edge i).form (t.pairCores q i)))

#print axioms quadratic_wilson
#print axioms quadratic_state
#print axioms Linked.quadratic_step
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow

theorem quadratic_states (i : Fin (A.h.n+1)) : (A.gaussState t ht q i).Quadratic := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨x,e⟩ := A.start_state t ht q
    rw [e]
    exact quadratic_state x
  | succ i ih =>
    rw [← Frame.transfer_quadratic (t.join i.castSucc i.succ rfl)]
    unfold gaussState
    rw [t.local_next ht q i.castSucc i.succ rfl]
    exact t.quadratic_step ht q _ _ ih

#print axioms quadratic_states
end Aligned
end YMCS.Torus.ParityClover.Grid
end
