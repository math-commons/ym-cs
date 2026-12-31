import ParityDriftResponse
/-!
# The full local one-clover difference gains one power of the inverse coupling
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

def driftCost (r : Rule p) (γ D K : ℝ) :=
  singleCost r + (1 + Phase.rowBound r γ D)^2 * r.K * K^2

lemma driftCost_pos (r : Rule p) (γ D K : ℝ) : 0 < driftCost r γ D K :=
  add_pos_of_pos_of_nonneg (singleCost_pos r)
    (mul_nonneg (mul_nonneg (sq_nonneg _) r.K_pos.le) (sq_nonneg _))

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

open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {γ D K : ℝ} (s₀ : Phase.Spatial p γ D) (a₀ : 0 ≤ K) (c₀ : BoundedLift l τ K)
variable (wide : 2 * radialCost p ≤ v.w.F)


include b shared tracks e s₀ a₀ c₀ wide in
theorem fresh_single (A : v.last.Tangent) :
    |v.fresh T ht m α (some i) A| ≤
      driftCost r γ D K * (v.w.x^3 / v.w.F) * ‖direction p.t A‖^2 := by
  have j := v.fresh_cost T ht a m b y q shared F tracks e i wide A
  have d := v.injected_cost T a m b F e i s₀ (lowLift v.w.D A)
  rw [← v.injection_response T ht m F e i A] at d
  have f := v.w.fp
  have u := v.w.xp
  have h := r.K_pos
  have w := d.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_lift a₀ c₀ v A) 2) (by positivity))
  have y₀ := (abs_add_le _ _).trans (add_le_add j w)
  rw [sub_add_cancel] at y₀
  refine y₀.trans_eq ?_
  unfold driftCost
  ring!

#print axioms driftCost_pos
#print axioms fresh_single
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
