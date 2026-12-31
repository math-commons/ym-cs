import ParityReleaseGrid
/-!
# A fixed band with no remaining cutoff on the high coordinates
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
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
variable (hg : 0 < g)
open YMCS.Curvature
variable (large : Release.threshold S.setup (3*(L*g/4)^3) ≤ stop L g v)
    (small : running (L:=L) (separationIndex v l u) g ≤ 1)
    (e : t.SharedReadings q)

def releasedBand (b : ℕ) :=
  (∑ i ∈ middle A.h.n w b, A.releasedDifference t ht q i) - A.complement t ht q b

theorem releasedBand_eq (b : ℕ) (hu : b ≤ u) (hw : b ≤ w) :
    A.releasedBand t ht q b =
      (∑ i : Fin (2*b), A.releasedDifference t ht q (A.index hu hw i)) -
        A.complement t ht q b := by
  rw [releasedBand,middle_sum A.length hu hw]
  rfl

include hg large small e in
theorem release_band (hl : 2 < l.val) (hu : b ≤ u) (hw : b ≤ w) :
    |interactingError (separationIndex v l u) (meshIndex l w) g hL -
      A.releasedBand t ht q b| ≤
      phasePrice S r P g (distance L (fraction (separationIndex v l u))) +
      cutoffPrice r g L (distance L (fraction (separationIndex v l u))) +
      Linked.outsideCost r * radius l b * (g/4) := by
  rw [add_right_comm]
  refine (abs_sub_le _ (A.middleDifference t ht q hu hw) _).trans
    (add_le_add (A.interacting_band t ht q hu hw hl hg e) ?_)
  have k : A.middleDifference t ht q hu hw =
      (∑ i ∈ middle A.h.n w b, A.localDifference t ht q i) - A.complement t ht q b := by
    rw [middle_sum A.length hu hw]
    rfl
  rw [k,releasedBand,sub_sub_sub_cancel_right,← sum_sub_distrib]
  simp only [localDifference,releasedDifference,sub_sub_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
    (A.release_grid t q hg large small e)

#print axioms releasedBand_eq
#print axioms release_band
end Aligned
end YMCS.Torus.ParityClover.Grid
end
