import ParityDriftFactor
/-!
# Retained quadratic expansion of the generated reference mean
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
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M)
open scoped ContDiff
open Torus.Vacuum.Germ
open Phase
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
local notation "physicalSource" => YMCS.Torus.Vacuum.Slice.Continuation.response
variable {f : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a f)
variable (c : v.Shared) (hu : Propagation.Box u)
    (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
open YMCS.Curvature.Jet Flow Drift
variable (i : Fin 2) {g : Fields (Cells.fine s.l s.M) → ℝ} (b : ReferenceLead (s.φ i) g α)
    (realMarks : ∀ i U V, (s.φ i U).im = (s.φ i V).im)
open YMCS.Degrees

def MeanError (s : PairStep 1) (i : Fin 2) (N : ℕ) (F : Series (AngleSlot s.M)) :=
  degreePart 2 F = F ∧ SpatialCost.cost (Resolution.meanPrice s (s.q i)) F ≤
    Resolution.meanBudget s (s.w i) N

include old ht e c b realMarks in
theorem generated_reference :
    ∃ F : Series (AngleSlot s.M), MeanError s i 2 F ∧
      ∀ u : AngleSlot s.M → ℝ, Propagation.Box u →
        Tendsto (fun t => (Probe.second (fun t : ℝ => Resolution.meanChange s (s.φ i)
          (expPoint s.p.t (t • u))) t).im) (𝓝[≠] 0)
          (𝓝 (α * mixedIntegral T u f g + (Degrees.ray u F 1).im)) := by
  obtain ⟨F,h,k,d⟩ := v.mean_second s.valid s.wp v.pair i 2
  refine ⟨F,⟨h,k⟩,?_⟩
  intro u hu
  have q := mark_second v old ht T u e c hu i b realMarks
  have a := (Complex.continuous_im.tendsto _).comp (d u hu)
  apply (q.add a).congr
  intro t
  change _ + (_ - Probe.second (fun r : ℝ => v.markAt i 4 (r • u)) t).im = _
  rw [Complex.sub_im,add_sub_cancel]

#print axioms generated_reference
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
