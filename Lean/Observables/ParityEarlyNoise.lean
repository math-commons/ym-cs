import ParityEarlyFaded
import ParityRootPair
/-!
# Cost of the signed part of an old entry on the unrestricted Gaussian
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

variable {a : Fin 2} {n : ℕ} {D E : Frame r X z}

namespace Passage
variable (v : Passage r X z ρ) (ht : 0 < τ) (b : Fin 2)
variable (f : v.first.Tangent → ℝ)
open Phase

variable (T : v.Core) {D₀ : ℝ} (u : 0 < D₀) (c : BoundedHigh l τ D₀)

def oldPrice (r : Rule p) (D x : ℝ) := highConstant p D ^ 2 * ((r.oddD+r.oddH) * (l.val:ℝ)^3) * x^2

include u c in
theorem faded_high (h : v.first.Faded a n f) :
    Signs.Test (fun Y => f (v.high T Y)) (oldPrice r D₀ v.w.x * z / (l.val:ℝ)^n) := by
  obtain ⟨φ,g,R,y⟩ := h
  have m := (has_gate (v.w.step v.d).move).pos
  have t := R.here (r.threshold_floor.trans v.w.start)
  have b : QuadPoly f := by
    obtain ⟨w,G,_,d⟩ := t
    rw [← funext y]
    simp_rw [jet_eq m p.room.live (chart_small p).le g d]
    exact RootJet.quad G (directionMap p.t)
  constructor
  · have e (y : Space2 l v.w.M) : v.high T y.ofLp =
        YMCS.Curvature.Block.Route.highMap (v.form T) y := v.high_match T y.ofLp
    unfold Signs.pull
    simp_rw [e]
    exact b.pull _
  intro Y
  rw [← y]
  have k := jet_bound (p:=p) m g t (v.high T Y)
  have s := high_norm u c v T Y
  have o : (r.oddD+r.oddH) * (z*v.first.scale)^3 ≤
      ((r.oddD+r.oddH)*(l.val:ℝ)^3) * v.w.x^3 := by
    rw [show (z*v.first.scale)^3 = _ from v.w.cube_scale]
    exact le_of_eq (by ring)
  have j := (Complex.abs_im_le_norm _).trans k
  have i₀ : 0 < (r.oddD+r.oddH) * (z*v.first.scale)^3 :=
    mul_pos (add_pos r.oddD_pos r.oddH_pos) (pow_pos (mul_pos v.w.hz v.w.prev.pos) _)
  refine j.trans ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) s 2)
    (div_le_div_of_nonneg_right o (by positivity)) (by positivity) (sq_nonneg _)).trans_eq ?_)
  have d : v.w.x * v.w.ε^2 = z := by
    rw [Layer.x,mul_assoc,show v.w.F * v.w.ε^2 = 1 from (v.w.step v.d).scale,mul_one]
  unfold oldPrice
  linear_combination (highConstant p D₀)^2 * ((r.oddD+r.oddH) * (l.val:ℝ)^3) * ‖Y‖^2 * v.w.x^2 / (l.val:ℝ)^n * d

#print axioms faded_high
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
