import ParityMovingResponse
/-!
# The leading conditional covariance for arbitrary complex test fields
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

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)


def complexSlope (F : s.InputField) (Y : Modes s.l s.M) :=
  let A := localLow s u
  let B := Bare.highField T Y
  jet F (A+B) - jet F A - (jet F B - jet F 0)

include old ht hu a₀

include hy in
theorem complex_sum :
    (s.w i:ℂ) * dualSum s.p.s₂ s.ε u (v.D i) Y (fun _ => True) 0 =
      jet (s.φ i) (localLow s u + Bare.highField T Y) - jet (s.φ i) (localLow s u) := by
  obtain ⟨V,W,hV,hW,e⟩ := paths v old ht T u Y i
  have j := dual_limit s.p.s₂ s.ε u (v.D i) Y hu (high_unit s.src Y hy) (fun _ => True)
  have z := second_factor (a:=fun t => s.φ i (V t)) (b:=fun t => s.φ i (W t)) j e
  have p := (has_gate s.move).pos
  exact tendsto_nhds_unique z ((jet_read (p:=s.p) a₀.valid.2 p a₀.rated hV).sub
    (jet_read (p:=s.p) a₀.valid.2 p a₀.rated hW))

include hy in
theorem complex_cross :
    (s.w i:ℂ) * dualSum s.p.s₂ s.ε u (v.D i) Y onlyOne 0 =
      complexSlope T u (s.φ i) Y := by
  have z : localLow s 0 = 0 := by
    simp only [localLow,atField,map_zero,smul_zero]
    funext c y j
    simp [filled,fill]
  rw [← dual_split _ _ _ _ _ hu (high_unit s.src Y hy) (no_first v i),mul_sub,
    complex_sum v old ht T u Y i hu hy a₀,
    complex_sum v old ht T 0 Y i disk_origin hy a₀,z,zero_add]
  rfl

theorem complex_limit :
    MarkLimit (cutLaw s) (scaledHigh v u i) (complexSlope T u (s.φ i)) := by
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
  rw [← complex_cross v old ht T u Y i hu y a₀]
  exact (dual_limit _ _ _ _ _ hu (high_unit s.src Y y) onlyOne).const_mul _

#print axioms complex_sum
#print axioms complex_cross
#print axioms complex_limit
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
