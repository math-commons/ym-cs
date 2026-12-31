import ParityDualMove
import ParityPolarForm
/-!
# Identification of the linear high response at first order in the low field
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
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
include old ht b hu hy

theorem mark_sum :
    (s.w i:ℂ) * dualSum s.p.s₂ s.ε u (v.D i) Y (fun _ => True) 0 =
      ((α * (m (localLow s u + Bare.highField T Y) - m (localLow s u)) : ℝ) : ℂ) := by
  obtain ⟨V,W,hV,hW,e⟩ := paths v old ht T u Y i
  have j := dual_limit s.p.s₂ s.ε u (v.D i) Y hu (high_unit s.src Y hy) (fun _ => True)
  have z := second_factor (a:=fun t => s.φ i (V t)) (b:=fun t => s.φ i (W t)) j e
  rw [tendsto_nhds_unique z ((b.read hV).sub (b.read hW))]
  push_cast
  ring

theorem mark_cross :
    (s.w i:ℂ) * dualSum s.p.s₂ s.ε u (v.D i) Y onlyOne 0 =
      ((α * crossTerm m (localLow s u) (Bare.highField T Y) : ℝ) : ℂ) := by
  have z : localLow s 0 = 0 := by
    simp only [localLow,atField,map_zero,smul_zero]
    funext c y j
    simp [filled,fill]
  rw [← dual_split _ _ _ _ _ hu (high_unit s.src Y hy) (no_first v i),mul_sub,
    mark_sum v old ht T u Y i b hu hy,mark_sum v old ht T 0 Y i b disk_origin hy,z,zero_add]
  simp only [crossTerm,← Complex.ofReal_sub,mul_sub]

#print axioms mark_sum
#print axioms mark_cross
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
