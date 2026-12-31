import ParityPhasePush
import ParityPhaseSite
/-!
# A depth-independent inverse coupling bound for the fluctuation phase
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
open YMCS.Curvature.Block
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open YMCS.SpatialCost
variable {d : Frame r X z} {x : Site d.grid} {f g : Field d.grid → ℂ} {b c : ℝ}
open TwoFields.Coarse
variable (v : Passage r X z ρ)

def oneStep (r : Rule p) := r.B * phaseCost l p.ε
def budget (r : Rule p) (β : ℝ) := 2*oneStep r / β

lemma cost_nn : 0 ≤ phaseCost l p.ε := by
  unfold phaseCost highPrice
  positivity

lemma oneStep_nn : 0 ≤ oneStep r := mul_nonneg r.pos.le cost_nn

lemma budget_nn {β : ℝ} (a : 0 < β) : 0 ≤ budget r β :=
  div_nonneg (mul_nonneg (by norm_num) oneStep_nn) a.le

lemma combine :
    budget r v.w.β / (l.val:ℝ) + r.B * (phaseCost l p.ε * v.w.ε^2) ≤
      budget r v.w.F := by
  have e : v.w.F * v.w.ε^2 = 1 := (v.w.step v.d).scale
  have a := v.w.fp
  have h : (l.val:ℝ) * v.w.F = v.w.β := v.ratio
  have u : (2:ℝ) ≤ l.val := by exact_mod_cast r.block
  rw [← h,← mul_assoc r.B,← oneStep]
  have i := oneStep_nn (r:=r)
  change 2*oneStep r / _ / _ + _ ≤ 2*oneStep r / _
  rw [show v.w.ε^2 = 1/v.w.F by exact (eq_div_iff a.ne').mpr ((mul_comm _ _).trans e)]
  field_simp
  nlinarith [mul_nonneg i (show 0 ≤ (l.val:ℝ)^2 - 2 by nlinarith)]

#print axioms combine
#print axioms budget_nn
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
