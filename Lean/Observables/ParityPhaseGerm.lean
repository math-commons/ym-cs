import ParityReferenceGerm
import ParityPhaseAccount
/-!
# Analytic paths in the classical background and the Wilson chart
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
namespace Phase
open scoped ContDiff
open Torus.Vacuum.Germ Torus.WilsonLoop.Marked.Ball.Slot
local notation "phaseOf" => Torus.ParityClover.Bare.turn
variable {V : ℝ → Field N} {A : Fields N}

theorem smooth_path (A : Fields N) : FieldAt (Wilson.path A) 0 := by
  intro e i j
  have g : Germ.LinkAt Angular.put ((0:ℝ) • asSpace A e) := by
    rw [zero_smul]; exact Angular.put_at
  exact (g i j).comp (f:=fun t : ℝ => t • asSpace A e) 0 (contDiffAt_id.smul contDiffAt_const)

def chart (V : ℝ → Field N) (t : ℝ) : AngleSlot N → ℝ :=
  fun i => Vacuum.coord (V t) i.1 i.2

theorem moving_phase (h : atIdentity V (vel (asSpace A))) (u : FieldAt V 0) :
    Tendsto (fun t => Wilson.phase (chart V t) / t^2) (𝓝[≠] 0)
      (𝓝 (Wilson.quadratic N A)) := by
  have e := zero_of_jet h
  refine Wilson.phase_limit ?_ ?_ A ?_
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mp
      (contDiffAt_pi.mp (u.coordinates e) i.1) i.2
  · funext i
    rw [chart,e,Germ.coord_one]
    rfl
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (Signal.coord_jet h) i.1) i.2

theorem smooth_center (v : Passage r X z ρ) (ht : 0 < τ)
    {V : ℝ → Field v.w.M} {A : Fields v.w.M}
    (h : atIdentity V (vel (asSpace A))) (u : FieldAt V 0) :
    FieldAt (fun t => v.w.E.center (V t)) 0 := by
  obtain ⟨_,old⟩ := v.w.edge.solved
  obtain ⟨o,r₀,m,_⟩ := Slice.data old
  have j := analytic_center v.w.D r₀ o ht m
  have e := zero_of_jet h
  have g := u.coordinates e
  intro i b c
  have k : Vacuum.coord (V 0) = 0 := by rw [e,Germ.coord_one]
  rw [← k] at j
  refine ((j i b c).comp (f:=fun t => Vacuum.coord (V t)) 0 g).congr_of_eventuallyEq ?_
  filter_upwards [u.back e,(identity_limit h).eventually (Signal.germs (v.w.step v.d).move).2]
    with t f y
  change v.w.E.center (V t) = v.w.D.center (V t) at y
  simp only [Function.comp_apply,f,y]

#print axioms smooth_path
#print axioms moving_phase
#print axioms smooth_center
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
