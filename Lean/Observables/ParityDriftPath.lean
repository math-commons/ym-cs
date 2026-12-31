import ParityDualMove
import ParityPhaseGerm
/-!
# Analytic joint paths for reading a signed law on the moving high slice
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
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M)
open scoped ContDiff
open Torus.Vacuum.Germ

def movingCenter (s : PairStep 1) (u : AngleSlot s.M → ℝ) (t : ℝ) :=
  s.E.center (expPoint s.p.t (t • u))

theorem smooth_low : FieldAt (movingCenter s u) 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,gate,cover,_,_⟩ := s.move.data
  have h := actual_at gate cover core (by simpa using cover.1 :
    ‖(0 : AngleSlot s.M → ℝ)‖ < _)
  intro e i j
  have g := h e i j
  rw [← zero_smul ℝ u] at g
  exact g.comp (f:=fun r : ℝ => r • u) 0 (contDiffAt_id.smul contDiffAt_const)

include old ht in
theorem smooth_joint :
    ∃ V : ℝ → Field (Cells.fine s.l s.M),
      atIdentity V (vel (asSpace (localLow s u + Bare.highField T Y))) ∧
      FieldAt V 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ R : CoreForm s.E s.p.t (t • u),
        V t = Comparison.displaced R s.ε (t • Y) := by
  obtain ⟨g,r,e⟩ := moving_offset s.move Y
  have d := start_moving r u
  rw [e 0 (by simpa using s.p.room.live.le) T] at d
  rw [vel_sum]
  refine ⟨_,variable_perturb (chart_ray s.cut old ht (has_gate s.move) u)
    (Z:=fun t : ℝ => t • g (t • u)) (by simp) d,?_,?_⟩
  · rw [← zero_smul ℝ u] at r
    refine field_displaced (smooth_low u) ?_
    exact contDiffAt_id.smul (r.comp (f:=fun t : ℝ => t • u) 0
      (contDiffAt_id.smul contDiffAt_const))
  have ray : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  filter_upwards [ray.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live)] with t b
  intro R
  have id : t • offset R s.ε Y = offset R s.ε (t • Y) := by
    change t • (s.ε • YMCS.HighForm.root R.symm (WithLp.toLp 2 Y : Space2 s.l s.M)) =
      s.ε • YMCS.HighForm.root R.symm (t • (WithLp.toLp 2 Y : Space2 s.l s.M))
    rw [map_smul,smul_comm]
  rw [e _ (by simpa using b) R,id]
  rfl

#print axioms smooth_low
#print axioms smooth_joint
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
