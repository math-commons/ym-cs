import ParityJointSteps
import ParityReleaseVolume
import ParityReleaseBound
/-!
# Uniform release over the complete signed trajectory

The depth and the largest input inverse temperature are unrestricted.
The threshold concerns only the final output scale.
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
namespace Linked
variable (t : Linked r X ρ initial h)
open Torus.ParityClover Torus.ParityClover.Flow
variable (ht : 0 < τ) (q : t.Readings) (i : Fin (h.n+1))
open YMCS.Curvature Release
variable {B : ℝ}
    (geom : ∀ c : Axis, (((t.frame 0).grid c).val:ℝ) = B * (t.frame 0).scale)
    (pos : 0 ≤ B) (large : Release.threshold p (3*B^3) ≤ (h.T (Fin.last h.n)).output)
    (small : z ≤ 1) (e : t.SharedReadings q)

def fullAt := (t.signed q i).read (t.standard i)

include geom in
lemma volume_edge : owners ((t.edge i).w.step (t.edge i).d) ≤ 3*B^3 * (t.edge i).w.β^3 := by
  have a := t.owner_count geom i
  rw [← t.frame_β] at a
  exact a

include geom pos large small e in
theorem price_at :
    |(q i).total - t.fullAt q i| ≤
      Release.cost r (3*B^3) * z^3 *
        ((t.frame i).scale^27 * exp (-(Release.rate p*(t.frame i).scale))) := by
  let w := (t.edge i).w
  have a : 0 ≤ 3*B^3 := by positivity
  have big : Release.threshold p (3*B^3) ≤ w.β := by
    change _ ≤ (t.system i).β
    rw [t.frame_β,t.scale _ i.isLt.le]
    have b : (1:ℝ) ≤ l.val := by exact_mod_cast l.pos
    have k : 0 ≤ (h.T (Fin.last h.n)).output := by
      rw [t.output]
      exact t.scale_cascade.nn _ le_rfl
    exact large.trans (le_mul_of_one_le_left k (one_le_pow₀ b))
  have low := loss_small w (t.edge i).d a (t.volume_edge i geom) big
  have y := release_error (s:=t.system i) (t.pairCores q i) (q i) (e i) low
  rw [← t.frame_β]
  exact y.trans (step_bound w (t.edge i).d a (t.volume_edge i geom) small)

def releasePrice (r : Rule p) (B : ℝ) :=
  Release.cost r (3*B^3) * Scales.reserve (Release.rate p) 26

include geom pos large small e in
theorem release_sum :
    ∑ i, |(q i).total - t.fullAt q i| ≤ releasePrice r B * z^3 := by
  refine (sum_le_sum fun i _ => t.price_at q i geom pos large small e).trans ?_
  rw [← mul_sum]
  have a := Release.cost_pos r (show 0 ≤ 3*B^3 by positivity)
  have b := t.positive
  exact (mul_le_mul_of_nonneg_left (fin_scales t.scale_cascade (Release.rate_pos p) 26)
    (mul_nonneg a (pow_nonneg b.le 3))).trans_eq (by unfold releasePrice; ring)

#print axioms price_at
#print axioms release_sum
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
