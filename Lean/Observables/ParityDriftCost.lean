import ParityDriftSplit
import ParityBondSize
/-!
# The two angular mean errors cost one inverse output coupling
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

open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution

def markCost (r : Rule p) :=
  r.K * powerPrice p.ε 4 + r.oddK * powerPrice p.ε 2

theorem markCost_pos (r : Rule p) : 0 < markCost r :=
  add_pos (mul_pos r.K_pos (powerPrice_pos p.room.scale _))
    (mul_pos r.oddK_pos (powerPrice_pos p.room.scale _))

theorem Retained.ChargedMean.all_fields {s : PairStep 1} {i : Fin 2}
    {b : ℝ} {n : ℕ} {D : Series (AngleSlot s.M)}
    (d : ChargedMean s i b n D) (u : AngleSlot s.M → ℝ) :
    |(evaluateReal D u).im| ≤ ‖u‖^2 * meanBudget s (Carry.weight b) n := by
  have k := part_bound D u 2
  rw [d.1] at k
  exact (Complex.abs_im_le_norm _).trans (k.trans
    (mul_le_mul_of_nonneg_left ((SpatialCost.boundNorm _ _).trans d.2) (sq_nonneg _)))

namespace Passage
variable (v : Passage r X z ρ)

theorem mean_cost :
    let s := v.w.step v.d
    meanBudget s (Carry.weight (r.leaf z v.w.β)) 2 +
      meanBudget s (Carry.weight (r.oddLeaf z v.w.β)) 1 ≤
      markCost r * v.w.x^3 / v.w.F := by
  have h := v.w.fp
  have a := powerPrice_pos p.room.scale 4
  change Carry.weight (r.leaf z v.w.β) * (powerPrice p.ε 4 / v.w.F^2) +
    Carry.weight (r.oddLeaf z v.w.β) * (powerPrice p.ε 2 / v.w.F^1) ≤ _
  rw [v.w.odd_leaf,pow_one]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (show Carry.weight (r.leaf z v.w.β) ≤ r.K * units z v.w.F from
      r.leaf_size v.w.hz v.w.floor) (by positivity : 0 ≤ powerPrice p.ε 4 / v.w.F^2)) _).trans ?_
  apply le_of_eq
  unfold markCost units Layer.x
  field_simp

#print axioms markCost_pos
#print axioms Retained.ChargedMean.all_fields
#print axioms mean_cost
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
