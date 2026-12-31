import ParityComplexSlope
/-!
# The mixed product on the actual conditioned law, with the complex jet retained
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

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)

variable {d : ℝ} (h₀ : s.TestField 0 (s.φ 0) b) (h₁ : s.TestField 1 (s.φ 1) d)
open YMCS.Degrees

def complexPair (F G : s.InputField) :=
  YMCS.Curvature.Jet.covariance (cutLaw s) (complexSlope T u F) (complexSlope T u G)

include old ht h₀ h₁ hu in
theorem complex_second :
    Tendsto (Probe.second (fun t : ℝ => v.directAt 4 (t • u))) (𝓝[≠] 0)
      (𝓝 (complexPair T u (s.φ 0) (s.φ 1))) := by
  letI := cut_prob s
  have e : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have c := (complex_limit v old ht T u 0 hu h₀).cov (complex_limit v old ht T u 1 hu h₁)
  have y := second_factor (a:=fun t : ℝ => v.directAt 4 (t • u)) (b:=fun _ => 0) (w:=1)
    c (by
      filter_upwards [e.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live)] with t h
      rw [sub_zero,one_mul,direct_factor v u (by simpa using h)]
      rfl)
  have z (t : ℝ) : Probe.second (fun _ => 0) t = 0 := by simp [Probe.second]
  simpa only [complexPair,z,sub_zero,one_mul] using y

set_option maxHeartbeats 1000000 in
theorem pair_below : v.directAt 2 u = 0 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ p v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P p v.D s.q t.radius v.pair.1)
  unfold Resolution.directAt
  apply mul_eq_zero_of_right
  unfold BoundMarks.pairBelow pairLow
  apply tsum_zero_of
  intro m
  split
  next h =>
    apply mul_eq_zero_of_right
    by_contra live
    exact (not_le.mpr h) (Response.marked_order v.probes v.P BoundMarks.tag
      (BoundMarks.factor s.p.s₂ p s.q) v.spare row YMCS.Marked.Rows.right m live).1
  rfl

#print axioms complex_second
#print axioms pair_below
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
