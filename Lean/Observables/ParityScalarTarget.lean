import ParityScalarTriangle
/-!
# Leading parity-odd comparison for the continuum diagonal and shear fields
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}

open Aligned Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {ht : 0 < τ} {hg : 0 < g} {ε : ℝ}
variable {n : ℕ}

/-- Transfer a numerical short-distance limit of the centered model to the
    actual continuum observable. The mesh parameter is eliminated inside u. -/
theorem leadingMatch.coefficient {c : ℝ} (d : leadingMatch hL hg v l)
    (a : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      |model (separationIndex v l u) g (meshIndex l w) - c| < ε) :
    Tendsto (fun u => continuumOdd hL (separationIndex v l u) hg) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [d _ (half_pos he),a _ (half_pos he)] with u x y
  obtain ⟨w,s,t⟩ := (x.and y).exists
  rw [Real.dist_eq]
  have i := abs_lt.mp s
  have j := abs_lt.mp t
  unfold oddDifference at i
  dsimp only at i
  exact abs_lt.mpr (by constructor <;> linarith only [i,j])

/-- One common choice works on every sufficiently small fixed cube. The
    comparison and equivalence are unconditional. The triangle estimate
    and one-sided Gaussian margin are alternative sufficient hypotheses. -/
theorem fixed_cube_target (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      (∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ CurlBounds S ht g A c C) ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧ gaussianComparison S r hL hg ht v P ∧
        (leadingMatch hL hg v l ↔ gaussianTest S r hL g ht v P) ∧
        (triangleTest S r hL g ht v P →
          leadingMatch hL hg v l ∧ ∀ᶠ u in atTop, detected hL hg v l u (reserve g)) ∧
        (∀ η : ℝ, 0 < η → retainsMargin S r hL g ht v P η →
          ∃ᶠ u in atTop, detected hL hg v l u (η/2)) := by
  obtain ⟨l,S,r,o,hl,c,d⟩ := fixed_cube_gaussian ht hg
  refine ⟨l,S,r,o,hl,c,?_⟩
  filter_upwards [d] with L a hL
  filter_upwards [a hL] with v f
  obtain ⟨P,y,h⟩ := f
  refine ⟨P,y,h,h.match_iff,fun x => ?_,fun _ k t => h.signal k t⟩
  have e := h.match_iff.mpr x.small
  exact ⟨e,e.signal⟩

#print axioms leadingMatch.coefficient
#print axioms fixed_cube_target
end YMCS.Torus.ParityClover.Grid
end
