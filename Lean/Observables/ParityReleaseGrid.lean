import ParityJointBand
import ParityReleaseSum
/-!
# Uniform conditioning removal in physical units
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

include hg in
theorem physical_size (c : Axis) :
    (((t.frame 0).grid c).val:ℝ) = L*g/4 * (t.frame 0).scale := by
  rw [t.origin_grid,A.scale_eq t]
  let m := separationIndex v l u
  let j := meshIndex l w
  change (count m j:ℝ) = L*g/4 * (4/(L/count m j*g))
  have h := count_pos m j
  field_simp

def physicalReleased (i : Fin (A.h.n+1)) :=
  t.fullAt q i / distance L (fraction (separationIndex v l u))

def cutoffPrice (r : Rule S.setup) (g L d : ℝ) :=
  Linked.releasePrice r (L*g/4) * (g/4)^3 * d^2

include hg large small e in
theorem release_grid :
    (∑ i, |A.physicalSigned t q i - A.physicalReleased t q i|) ≤
      cutoffPrice r g L (distance L (fraction (separationIndex v l u))) := by
  have l₀ := large
  rw [← A.endpt] at l₀
  have u₀ := t.release_sum q (A.physical_size t hg) (by positivity) l₀ small e
  have hd := (geom (separationIndex v l u) hL).distance_pos
  simp only [physicalSigned,physicalReleased,← t.signed_step q _ e,← sub_div,abs_div,
    abs_of_pos hd,← Finset.sum_div]
  apply (div_le_iff₀ hd).mpr
  exact u₀.trans_eq (by unfold cutoffPrice running; ring)

def releasedDifference (i : Fin (A.h.n+1)) :=
  A.physicalReleased t q i - A.physicalFree t ht q i

def releasedBalance := (∑ i, A.releasedDifference t ht q i) - A.terminalCoeff t ht q

include hg large small e in
theorem released_balance :
    |interactingError (separationIndex v l u) (meshIndex l w) g hL -
      A.releasedBalance t ht q| ≤
      phasePrice S r P g (distance L (fraction (separationIndex v l u))) +
      cutoffPrice r g L (distance L (fraction (separationIndex v l u))) := by
  refine (abs_sub_le _ (A.balance t ht q) _).trans (add_le_add
    (A.interacting_balance t ht q hg e) ?_)
  rw [balance,releasedBalance,sub_sub_sub_cancel_right,← sum_sub_distrib]
  simp only [localDifference,releasedDifference,sub_sub_sub_cancel_right]
  exact (abs_sum_le_sum_abs _ _).trans (A.release_grid t q hg large small e)

#print axioms physical_size
#print axioms release_grid
#print axioms released_balance
end Aligned
end YMCS.Torus.ParityClover.Grid
end
