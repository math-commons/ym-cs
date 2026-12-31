import SpatialSignature
import WilsonRegularity
/-!
# Continuum detection in the normalized level-one theory

Only positivity of the physical coupling is required. The signed signal is
bounded away from zero after multiplication by the fifth power of the
separation. The explicit numerical coefficient uses a further centered limit.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}


theorem fixed_cube_matching (hg : 0 < g) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop,
        leadingMatch hL hg v l ∧
        (∀ᶠ u in atTop, detected hL hg v l u (reserve g)) ∧
        ((∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ w in atTop,
           |model (separationIndex v l u) g (meshIndex l w) - predictedOdd g| < ε) →
          Tendsto (fun u => continuumOdd hL (separationIndex v l u) hg) atTop
            (𝓝 (predictedOdd g)) ∧
          Tendsto (fun u =>
            let m := separationIndex v l u
            distance L (fraction m)^5 * (mixed hg (geom m hL) (-1)).im) atTop
            (𝓝 (-predictedOdd g))) := by
  obtain ⟨l,p,s,h⟩ := fixed_cube_spatial (τ:=1) (by norm_num) hg Cube.wilson_regular
  refine ⟨l,p,s,?_⟩
  filter_upwards [h] with L f hL
  exact (f hL).mono (fun _ t => ⟨t.1,t.1.signal,t.2.2⟩)

/-- At every sufficiently short separation on this ladder the continuum
pair has opposite strict signs at levels one and minus one. The level-one
pair differs from pure Yang–Mills at every positive coupling. -/
theorem fixed_cube_parity (hg : 0 < g) :
    ∃ η : ℝ, 0 < η ∧ ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∀ᶠ u in atTop,
        continuumOdd hL (separationIndex v l u) hg ≤ -η ∧
        Signal hg (geom (separationIndex v l u) hL) := by
  obtain ⟨l,p,s,h⟩ := fixed_cube_matching hg
  refine ⟨reserve g,reserve_pos hg,l,p,s,?_⟩
  filter_upwards [h] with L f hL
  exact (f hL).mono (fun _ t => t.2.1)

#print axioms fixed_cube_matching
#print axioms fixed_cube_parity
end YMCS.Torus.ParityClover.Grid
end
