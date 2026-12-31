import ParityDriftProject
import ParityDriftTest
import ParityLiftNorm
/-!
# The covariance with the accumulated phase is a small single-clover correction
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

open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {γ D K : ℝ} (s₀ : Phase.Spatial p γ D) (a₀ : 0 ≤ K) (c₀ : BoundedLift l τ K)
variable (wide : 2 * radialCost p ≤ v.w.F)

local instance responseMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance responseBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

include e in
lemma injection_response (A : v.last.Tangent) :
    v.phaseInjection T ht m F i α A = α * crossTerm (v.insertionMark m i)
      (lowLift v.w.D A) (phaseDisplacement v T F (lowLift v.w.D A)) := by
  exact congrArg (α * ·)
    (projected_pair (YMCS.Curvature.Block.Route.highMap (v.form T))
      (YMCS.Curvature.Block.Route.lowMap v.w.D) (v.correction_quad F) (v.insertion_quad m e i) A)

include b e s₀ in
lemma injected_cost (A : v.first.Tangent) :
    |α * crossTerm (v.insertionMark m i) A (phaseDisplacement v T F A)| ≤
      (1 + rowBound r γ D)^2 * r.K * (v.w.x^3 / v.w.F) * ‖direction p.t A‖^2 := by
  let B := phaseDisplacement v T F A
  let f := v.insertionMark m i
  have n := v.insertion_quad m e i
  have j : crossTerm f A (v.w.F^2 • B) = v.w.F^2 * crossTerm f A B :=
    map_smul (crossLinear n.1 n.2 A) _ _
  have h := v.real_cross a m b i A (v.w.F^2 • B)
  have c := v.w.fp
  rw [j,mul_left_comm,abs_mul,abs_of_nonneg (sq_nonneg _)] at h
  apply (mul_le_mul_iff_right₀ (show 0 < v.w.F^2 by positivity)).mp
  refine h.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (displaced_bound v T s₀ F A) _) 2)
    (mul_pos r.K_pos (units_pos v.w.hz v.w.fp)).le).trans_eq ?_)
  unfold units Layer.x
  field_simp

#print axioms injection_response
#print axioms injected_cost
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
