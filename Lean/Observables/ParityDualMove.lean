import ParityDualProbe
import LocalJetInsertion
/-!
# The actual simultaneous displacement at a moving conditional center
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
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)
    {m : Fields (Cells.fine s.l s.M) → ℝ} (b : ReferenceLead (s.φ i) m α)

def localLow (s : PairStep 1) (u : AngleSlot s.M → ℝ) : Fields (Cells.fine s.l s.M) :=
  filled (Slice.response s.B (atField (s.p.t/2) u))

theorem no_first : noFirst (v.D i) :=
  s.no_linear v.pair s.wp (fun j => (s.valid j).2) i

include old ht in
theorem paths :
    ∃ V W : ℝ → Field (Cells.fine s.l s.M),
      atIdentity V (vel (asSpace (localLow s u + Bare.highField T Y))) ∧
      atIdentity W (vel (asSpace (localLow s u))) ∧
      ∀ᶠ t : ℝ in 𝓝 0, s.φ i (V t) - s.φ i (W t) =
        (s.w i:ℂ) * ((t:ℂ)^2 * dualSum s.p.s₂ s.ε u (v.D i) Y (fun _ => True) t) := by
  obtain ⟨V,hV,e⟩ := joint_ray s.cut s.move old ht s.p.room.live T u Y
  have hW := chart_ray s.cut old ht (has_gate s.move) u
  rw [vel_sum]
  refine ⟨V,_,hV,hW,?_⟩
  have ray : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  filter_upwards [e,ray.eventually (Metric.ball_mem_nhds 0 s.p.room.live),
    shrink_box Y (div_pos s.p.room.scale s.pos)] with t k ht' y
  obtain ⟨R,c,r⟩ := v.pair.2 (t • u) (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp ht').le)
  rw [k R,r i _ y,center_word v.P R v.temp v.width s.q r i,← dual_value _ _ _ _ _ (no_first v i)]
  unfold atLow
  ring

#print axioms no_first
#print axioms paths
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
