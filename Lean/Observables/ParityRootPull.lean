import ParityRootColumn
/-!
# Each row of the phase correction is quadratic on the true noise space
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

open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData ScoreRows.Propagation
open Retained
variable {γ D : ℝ} (v : Passage r X z ρ) (T : v.Core)
variable (s : Spatial p γ D)
variable (F : Account v.first)
local notation "Noise" => Space2 l v.w.M

def slot (i : AngleSlot (Cells.fine l v.w.M)) :=
  (directionMap p.t i).comp (YMCS.Curvature.Block.Route.highMap (v.form T))

lemma slot_at (i : AngleSlot (Cells.fine l v.w.M)) (Y : Noise) :
    slot v T i Y = Retained.direction p.t (v.high T Y.ofLp) i := by
  have d : v.high T Y.ofLp =
      YMCS.Curvature.Block.Route.highMap (v.form T) Y := v.high_match T Y.ofLp
  rw [d]
  rfl

def localPhase (x : Site (Cells.fine l v.w.M)) (Y : Noise) :=
  (Retained.jet (F.field x) (v.high T Y.ofLp)).im

theorem local_form (x : Site (Cells.fine l v.w.M)) :
    ∃ H : Series (AngleSlot (Cells.fine l v.w.M)),
      YMCS.SpatialCost.cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) H ≤ budget r v.w.β ∧
      localPhase v T F x = RootJet.form H (slot v T) := by
  have u := F.localCost x
  obtain ⟨b,H,k,e⟩ := u.rated (r.threshold_floor.trans v.w.start)
  refine ⟨H,k,?_⟩
  funext Y
  rw [localPhase,jet_eq (has_gate (v.w.step v.d).move).pos p.room.live (chart_small p).le
    u.fixed e,RootJet.form]
  simp only [slot_at]
  rfl

def errorForm (Y : Noise) := F.jetSum (v.high T Y.ofLp)

theorem error_quad : QuadPoly (errorForm v T F) := by
  refine QuadPoly.sum univ (localPhase v T F) ?_
  intro x
  obtain ⟨H,_,e⟩ := local_form v T F x
  rw [e]
  exact RootJet.quad _ _

#print axioms slot_at
#print axioms local_form
#print axioms error_quad
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
