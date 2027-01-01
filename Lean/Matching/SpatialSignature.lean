import WilsonSpatial
/-!
# Continuum matching conditional only on the deterministic kernel estimate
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


theorem fixed_cube_spatial (ht : 0 < τ) (hg : 0 < g) (h : WilsonRegular) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop,
        leadingMatch hL hg v l ∧
        (∀ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL)) ∧
        ((∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ w in atTop,
           |model (separationIndex v l u) g (meshIndex l w) - predictedOdd g| < ε) →
          Tendsto (fun u => continuumOdd hL (separationIndex v l u) hg) atTop
            (𝓝 (predictedOdd g)) ∧
          Tendsto (fun u =>
            let m := separationIndex v l u
            distance L (fraction m)^5 * (mixed hg (geom m hL) (-1)).im) atTop
            (𝓝 (-predictedOdd g))) := by
  obtain ⟨l,S,r,odd,size,⟨a,c,C,ha,hc,_,d⟩,t⟩ := fixed_cube_gaussian ht hg
  refine ⟨l,odd,size,?_⟩
  filter_upwards [t] with L f hL
  filter_upwards [f hL] with v q
  obtain ⟨P,_,b⟩ := q
  have z := ((h.paths hg (by omega) ha hc d).sufficient b).small
  have m := b.match_iff.mpr z
  exact ⟨m,m.signal.mono (fun _ k => k.2),fun j => (opposite_limits b z j).2⟩

#print axioms fixed_cube_spatial
end YMCS.Torus.ParityClover.Grid
end
