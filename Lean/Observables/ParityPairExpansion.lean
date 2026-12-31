import ParityPairSecond
/-!
# Signed conditional covariance, split into a cutoff Gaussian pair and a priced series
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
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)
    {m : Fields (Cells.fine s.l s.M) → ℝ} (b : ReferenceLead (s.φ i) m α)
open YMCS.Curvature.Jet
open Torus.ParityClover.Flow
local notation "jcov" => YMCS.Curvature.Jet.covariance
open YMCS.Degrees
variable {f g : Fields (Cells.fine s.l s.M) → ℝ}
  (a₁ : ReferenceLead (s.φ 0) f α) (a₂ : ReferenceLead (s.φ 1) g α)

def cutoffPair (f g : Fields (Cells.fine s.l s.M) → ℝ) :=
  Response.cov (cutLaw s) (crossed T u f) (crossed T u g)

def PairRemainder (s : PairStep 1) (F : Series (AngleSlot s.M)) :=
  degreePart 2 F = F ∧ SpatialCost.cost (Resolution.retainedPrice s) F ≤
    Resolution.retainedBudget s 2

include old ht a₁ a₂ v in
theorem pair_expansion :
    ∃ F : Series (AngleSlot s.M), PairRemainder s F ∧
      ∀ u : AngleSlot s.M → ℝ, (∀ i, |u i| ≤ 1) →
       Tendsto (Probe.second (fun t : ℝ => s.covariance (expPoint s.p.t (t • u))))
         (𝓝[≠] 0) (𝓝 (((α^2 * cutoffPair T u f g : ℝ):ℂ) + Degrees.ray u F 1)) := by
  obtain ⟨F,h,k,e⟩ := v.second_error 2
  refine ⟨F,⟨h,k⟩,?_⟩
  intro u d
  have du : disk (atLow u) := by intro j; simpa [atLow] using d j
  have a := (direct_second v old ht T u a₁ a₂ du).add (e u d)
  refine a.congr' (Eventually.of_forall fun t => ?_)
  change Probe.second (fun r : ℝ => v.directAt 4 (r • u)) t + (_ -
    Probe.second (fun r : ℝ => v.directAt 4 (r • u)) t) = _
  rw [add_sub_cancel]

theorem PairRemainder.bound {F : Series (AngleSlot s.M)} (e : PairRemainder s F)
    (d : ∀ i, |u i| ≤ 1) :
    ‖Degrees.ray u F 1‖ ≤ Resolution.retainedBudget s 2 := by
  rw [Degrees.unit u d]
  exact (Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans e.2)

#print axioms pair_expansion
#print axioms PairRemainder.bound
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
