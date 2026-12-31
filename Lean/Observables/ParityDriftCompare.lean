import ParityDriftFee
import ParityDriftCost
import ParityBondDivide
/-!
# Separating the covariance with the accumulated phase error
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

local instance compareMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance compareBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩


def phaseInjection (α : ℝ) (A : v.last.Tangent) :=
  α * v.incrementFor T ht m i F.jetSum A

include e in
lemma increment_split (A : v.last.Tangent) :
    v.incrementFor T ht m i (F.actual m) A =
      v.incrementFor T ht m i m.H A + v.incrementFor T ht m i F.jetSum A := by
  let K := (v.edgeOf ht (v.form T)).K
  let g := v.insertionMark m i
  have j (B : v.last.Tangent) :
      K.pair (F.actual m) g B = K.pair m.H g B + K.pair F.jetSum g B := by
    change (K.law B).cov (F.actual m) g =
      (K.law B).cov m.H g + (K.law B).cov F.jetSum g
    rw [Average.cov_flip,Average.cov_flip _ m.H,Average.cov_flip _ F.jetSum]
    exact (K.law B).cov_add (v.insertion_quad m e i).1 m.h (v.correction_quad F).1
  unfold incrementFor
  dsimp only
  erw [j A,j 0]
  ring

include e in
theorem fresh_split (A : v.last.Tangent) :
    v.fresh T ht m α (some i) A - v.phaseInjection T ht m F i α A =
      (Retained.jet (v.generated (some i)) A).im -
        α * v.incrementFor T ht m i (F.actual m) A := by
  rw [v.increment_split T ht m F e i A,mul_add]
  exact sub_sub _ _ _

#print axioms increment_split
#print axioms fresh_split
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
