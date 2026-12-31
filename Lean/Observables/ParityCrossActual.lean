import ParityCrossPass
import ParityReferenceChain
/-!
# The new connected term on the physical real-reference channel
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
open YMCS.Degrees
variable (a : Reference v.first) (m : v.first.Response)
    (q : Resolution ((v.w.step v.d).otherCarry
      ((v.w.rawPair v.d a).fixed 0) ((v.w.rawPair v.d a).fixed 1)))
    (b : Paired a m α)

def newPair (A : v.last.Tangent) :=
  let K := (v.edgeOf ht (v.form T)).K
  K.pair m.X m.Y A - K.pair m.X m.Y 0

def crossing := (v.w.step v.d).cross (a.φ 0) (a.φ 1)

include b q in
theorem pair_correction :
    ∃ F : Series (AngleSlot v.w.M), PairRemainder (v.w.step v.d) F ∧
      ∀ u : AngleSlot v.w.M → ℝ, (∀ i, |u i| ≤ 1) →
       Tendsto (Probe.second (fun t : ℝ => v.crossing a (expPoint p.t (t • u))))
         (𝓝[≠] 0) (𝓝 (((α^2 * (Ball.factor v.radius *
            v.newPair T ht m (coarse (v.w.step v.d) u)) : ℝ):ℂ) + Degrees.ray u F 1)) := by
  obtain ⟨C,c⟩ := v.w.edge.solved
  let s := (v.w.step v.d).other ((v.w.rawPair v.d a).fixed 0) ((v.w.rawPair v.d a).fixed 1)
  obtain ⟨F,h,e⟩ := pair_expansion (s:=s) q (C:=C) c ht T b.left b.right
  refine ⟨F,h,?_⟩
  intro u d
  have j := e u d
  rw [s.cross_eq] at j
  have y : cutoffPair (s:=s) T u m.X m.Y = Ball.factor v.radius *
      v.newPair T ht m (coarse (v.w.step v.d) u) :=
    v.cutoff_formula T ht u m.x b.left.quadratic m.y b.right.quadratic
  rw [y] at j
  exact j

#print axioms pair_correction
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
