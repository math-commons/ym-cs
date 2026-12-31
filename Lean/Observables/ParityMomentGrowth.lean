import ParityMomentBox
import ParityMomentFree
/-!
# Global bounds on products of two high derivatives along a low ray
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


open YMCS.Curvature
variable (hu : Propagation.Box u)
attribute [local instance] cutMeasure cutBorel
open YMCS.Conditioned

variable {h : v.first.Tangent → ℝ}


def linearRead (f : v.first.Tangent → ℝ) (c : ℝ) (Y : Modes l v.w.M) :=
  c * crossed (s:=v.w.step v.d) T u f Y

theorem linear_map (d : QuadPoly f) (c : ℝ) :
    ∃ L : Space2 l v.w.M →L[ℝ] ℝ, ∀ Y, v.linearRead T u f c Y = L (WithLp.toLp 2 Y) := by
  let B := crossLinear d.1 d.2 (localLow (v.w.step v.d) u)
  refine ⟨c • B.comp (YMCS.Curvature.Block.Route.highMap (v.form T)),fun Y => ?_⟩
  rw [linearRead,crossed,v.high_match]
  rfl

def MixedBound (f : v.first.Tangent → ℝ) (c A : ℝ) :=
  QuadPoly f ∧ 0 ≤ A ∧ ∀ Y, (∀ j, ‖Y j‖ ≤ 1) → |v.linearRead T u f c Y| ≤ A

theorem product_growth {c d A B : ℝ}
    (p : v.MixedBound T u f c A) (q : v.MixedBound T u g d B) :
    YMCS.Conditioned.Growth (fun Y => v.linearRead T u f c Y * v.linearRead T u g d Y) (A * B) 1 := by
  refine homogeneous_bound (mul_nonneg p.2.1 q.2.1) ?_ ?_ ?_
  · obtain ⟨L,h⟩ := v.linear_map T u p.1 c
    obtain ⟨M,j⟩ := v.linear_map T u q.1 d
    simp only [h,j]
    exact (L.continuous.comp (PiLp.continuous_toLp _ _)).mul
      (M.continuous.comp (PiLp.continuous_toLp _ _))
  · obtain ⟨L,h⟩ := v.linear_map T u p.1 c
    obtain ⟨M,j⟩ := v.linear_map T u q.1 d
    intro t Y
    rw [h,j,h,j,WithLp.toLp_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  intro Y h
  rw [abs_mul]
  exact mul_le_mul (p.2.2 Y h) (q.2.2 Y h) (abs_nonneg _) p.2.1

#print axioms linear_map
#print axioms product_growth
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
