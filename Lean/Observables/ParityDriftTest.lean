import ParityDriftBound
import ParityRootPair
/-!
# Measuring the real reference mark on two different fields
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

include b in
theorem real_cost (A : v.first.Tangent) :
    |α * (v.insertionMark m i A - v.insertionMark m i 0)| ≤
      ‖direction p.t A‖^2 * (r.K * units z v.w.F) := by
  have e : Retained.jet (a.φ i) A =
      ((α * (v.insertionMark m i A - v.insertionMark m i 0) : ℝ) : ℂ) :=
    ((v.insertion_lead a m b i).read (Clover.path_tangent A)).limUnder_eq
  rw [← Real.norm_eq_abs,← Complex.norm_real,← e]
  refine (jet_bound (p:=p) (has_gate (v.w.step v.d).move).pos
    (a.regular i).2 ((a.size i).here (r.threshold_floor.trans v.w.start)) A).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((weight_ge (r.leaf_pos v.w.hz v.w.start).le).trans (r.leaf_size v.w.hz v.w.floor))
    (sq_nonneg _)

include b in
theorem real_cross (A B : v.first.Tangent) :
    |α * crossTerm (v.insertionMark m i) A B| ≤
      (‖direction p.t A‖ + ‖direction p.t B‖)^2 * (r.K * units z v.w.F) := by
  let f := v.insertionMark m i
  have h : 2 * (α * crossTerm f A B) =
      α * (f (A+B) - f 0) - α * (f (A-B) - f 0) := by
    unfold crossTerm
    linear_combination α * ((v.insertion_lead a m b i).quadratic A B)
  have j : direction p.t (A+B) = direction p.t A + direction p.t B := by
    funext x
    exact map_add (directionMap p.t x) A B
  have k : direction p.t (A-B) = direction p.t A - direction p.t B := by
    funext x
    exact map_sub (directionMap p.t x) A B
  have t := mul_pos r.K_pos (units_pos v.w.hz v.w.fp)
  have n := (abs_sub _ _).trans (add_le_add (v.real_cost a m b i (A+B))
    (v.real_cost a m b i (A-B)))
  rw [← h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),j,k] at n
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp
  refine n.trans ?_
  rw [two_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) t.le)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2) t.le)

#print axioms real_cost
#print axioms real_cross
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
