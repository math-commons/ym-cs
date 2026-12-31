import ParityMovingFactor
import ParityMovingCovariances
/-!
# Six bounded rays for the normalized second variation at a fixed cut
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


open YMCS.Degrees YMCS.MeanSeries
namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet YMCS.Curvature.Scales
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)

open YMCS.Marked.Rows YMCS.Occurrence

open Carry.Retained Torus.ParityClover.Bare
variable (u : AngleSlot s.M → ℝ)

open Response Carry ScoreRows
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
variable (c : v.Shared) (hu : Propagation.Box u)
    (realMarks : ∀ i U V, (s.φ i U).im = (s.φ i V).im)

open Torus.ParityClover Torus.ParityClover.Flow
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.WilsonLoop.Marked.Ray
variable {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0) {α : ℝ}
    {f g h : Fields (Cells.fine s.l s.M) → ℝ}
    (e : Phase.MeasuresPhase s.laws.a h)
    (b₀ : ReferenceLead (s.φ 0) f α) (b₁ : ReferenceLead (s.φ 1) g α)

def liftedCross (f : Fields (Cells.fine s.l s.M) → ℝ) (X : Tagged s.l s.M) :=
  crossed T u f (BoundMarks.highClip v.P X)

include old ht hu in
theorem first_limit (i : Fin 2) (b : ReferenceLead (s.φ i) f α) :
    BoundedRay v.highLaw (v.firstRay u i) (fun X => α * v.liftedCross u T f X) := by
  have d : disk (atLow u) := by intro j; simpa [atLow] using hu j
  have w := Carry.Retained.scaled_limit v old ht T u i b d
  have g : gaussian (Free s.l s.M) v.P = cutLaw s := by
    rw [YMCS.Curvature.Jet.gaussian,v.temp,v.width]; rfl
  rw [← g] at w
  have y := (clip_limit v.P w).real
  simp only [Complex.ofReal_re] at y
  exact y

include old ht hu e c in
theorem phase_limit :
    BoundedRay v.highLaw (v.phaseRay u) (v.liftedCross u T h) := by
  have w := slope_dominated v u hu
  have g : gaussian (Free s.l s.M) v.P = cutLaw s := by
    rw [YMCS.Curvature.Jet.gaussian,v.temp,v.width]; rfl
  rw [← g] at w
  have y := (clip_limit v.P w).imaginary
  have r : (fun X : Tagged s.l s.M => (mixedSlope v u (BoundMarks.highClip v.P X) 0).im) =
      v.liftedCross u T h := by
    funext X
    exact phase_cross v old ht T u _ e c hu (by
      simpa only [v.temp,v.width] using BoundMarks.highClip_mem v.P X)
  rw [r] at y
  exact y

theorem high_limit (i : Fin 2) :
    BoundedRay v.highLaw (v.markRay u i) (v.markRay u i 0) := by
  have y := ((MarkLimit.const v.highLaw (s.w i:ℂ)).product
    (v.moving_part u (some i) 2)).real
  simp only [Complex.re_ofReal_mul] at y
  exact y

theorem mean_limit (i : Fin 2) :
    Tendsto (v.meanRay u i) (𝓝 0) (𝓝 (v.meanRay u i 0)) := by
  letI : IsProbabilityMeasure v.highLaw := gaussian_prob _ _
  exact ((Complex.continuous_re.tendsto _).comp (v.marked_limit u i).mean).const_mul _

#print axioms first_limit
#print axioms phase_limit
#print axioms high_limit
#print axioms mean_limit
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
