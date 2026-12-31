import ParityDriftCompare
/-!
# Local perturbative error of either mixed single-clover insertion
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

def singleCost (r : Rule p) :=
  2 * (radialCost p * (r.K * correctionPrice p) + markCost r)

lemma singleCost_pos (r : Rule p) : 0 < singleCost r :=
  mul_pos (by norm_num) (add_pos
    (mul_pos (radial_pos p) (mul_pos r.K_pos (Carry.correction_pos p))) (markCost_pos r))

namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open Phase YMCS.Curvature.Jet.Response
variable (a : Reference v.first) (m : v.first.Response)
    (b : Paired a m α) (y : RealBond v.first)
    (q : (v.w.splitTests v.d a y).Terms) (shared : q.Shared)
    (F : Account v.first) (tracks : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)
open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution


variable (wide : 2 * radialCost p ≤ v.w.F)

include b shared tracks e wide in
theorem fresh_cost (A : v.last.Tangent) :
    |v.fresh T ht m α (some i) A - v.phaseInjection T ht m F i α A| ≤
      singleCost r * (v.w.x^3 / v.w.F) * ‖direction p.t A‖^2 := by
  rw [v.fresh_split T ht m F e i A]
  obtain ⟨D,R,d,w,k⟩ := v.mark_global T ht a m b y q shared F tracks e i
  have h : |v.angularError D A + v.angularError R A| ≤
      ‖direction p.t A‖^2 * (markCost r * v.w.x^3 / v.w.F) := by
    refine (abs_add_le _ _).trans ((add_le_add (d.all_fields (direction p.t A))
      (w.all_fields (direction p.t A))).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left v.mean_cost (sq_nonneg _)
  have f := v.w.fp
  have g := v.generated_cost ht i A
  rw [show r.K * correctionPrice p * v.w.x^3 =
    v.w.F * (r.K * correctionPrice p * v.w.x^3 / v.w.F) by field_simp] at g
  have l₀ := k A
  rw [mul_left_comm α,add_assoc] at l₀
  refine (remove_factor f wide v.radial_cost g h l₀).trans_eq ?_
  unfold singleCost
  ring

#print axioms singleCost_pos
#print axioms fresh_cost
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
