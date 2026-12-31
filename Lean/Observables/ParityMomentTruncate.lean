import ParityMomentGrowth
/-!
# Cost of removing the cutoff from one insertion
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


private lemma scaled_cov {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ) (a b c : ℝ) :
    cov μ (fun X => a * f X) (fun X => b * g X * (c * h X)) =
      a*b*c * cov μ f (fun X => g X * h X) := by
  have y (X : Ω) : b*g X * (c*h X) = (b*c) * (g X * h X) := by ring
  have z (X : Ω) : a*f X * (b*c * (g X * h X)) = (a*b*c) * (f X * (g X * h X)) := by ring
  simp only [cov,y,z,integral_const_mul]
  ring

def insertPrice (s : PairStep 1) (A B C : ℝ) :=
  4 * escape s * (A * (B * C)) * (owners s * YMCS.Conditioned.base Colour.Triple)^2

theorem insert_error {a b c A B C : ℝ}
    (d : YMCS.Conditioned.Growth (fun Y => a * v.highDifference T h Y) A 1)
    (j : v.MixedBound T u f b B) (k : v.MixedBound T u g c C)
    (hr : 0 < v.radius) (small : escape (v.w.step v.d) ≤ 1) :
    |a*b*c * (v.localInsertion T u h f g - v.freeInsertion T u h f g)| ≤
      insertPrice (v.w.step v.d) A B C := by
  have r := d.cov_error (v.product_growth T u j k) hr small
  unfold linearRead at r
  rw [scaled_cov,scaled_cov,← mul_sub] at r
  exact r

#print axioms insert_error
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
