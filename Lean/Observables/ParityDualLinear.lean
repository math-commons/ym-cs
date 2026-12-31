import ParityDualLaw
/-!
# Limit in the physical law, with the actual normalization of each mark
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

def scaledHigh (t : ℝ) (Y : Modes s.l s.M) :=
  (s.w i:ℂ) * dualSum s.p.s₂ s.ε u (v.D i) Y onlyOne t

def crossed (m : Fields (Cells.fine s.l s.M) → ℝ) (Y : Modes s.l s.M) :=
  crossTerm m (localLow s u) (Bare.highField T Y)

variable (hu : disk (atLow u))

include old ht b hu in
theorem scaled_limit :
    MarkLimit (cutLaw s) (scaledHigh v u i) (fun Y => ((α * crossed T u m Y:ℝ):ℂ)) := by
  have hx := (cut_ae s).mono fun Y y => high_unit s.src Y y
  have small : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one] with t h using by simpa using h
  refine ⟨?_,⟨‖(s.w i:ℂ)‖ * ‖v.D i‖,?_⟩,?_⟩
  · filter_upwards [small] with t h
    exact aestronglyMeasurable_const.mul (dual_measurable _ _ _ _ hu hx h)
  · filter_upwards [small] with t h
    filter_upwards [hx] with Y y
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (dual_norm _ _ _ _ _ hu y onlyOne h) (norm_nonneg _))
  filter_upwards [cut_ae s] with Y y
  unfold crossed
  rw [← mark_cross v old ht T u Y i b hu y]
  exact (dual_limit _ _ _ _ _ hu (high_unit s.src Y y) onlyOne).const_mul _

theorem load_linear (t : ℝ) :
    (fun Y => (s.w i:ℂ) * linearHigh v (t • u) i Y) =
      (fun Y => (t:ℂ) * scaledHigh v u i t Y) := by
  funext Y
  unfold linearHigh scaledHigh
  rw [dual_piece _ _ _ _ _ (no_first v i)]
  ring

#print axioms scaled_limit
#print axioms load_linear
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
