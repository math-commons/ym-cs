import ParityOddCluster
import LoopClover
import LoopMarkedCenteredWord
import WilsonGrid
/-!
# The actual clover has support in a three-link neighbourhood
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Ward.Path YMCS.SpatialCost YMCS.RowSubstitution
variable {N : Shape} {β a r t b d : ℝ}


def Near (x y : Site N) := dist (locate x) (locate y) ≤ 3

lemma backwards (x : Site N) (i : Axis) (s : Bool) :
    dist (locate x) (locate (back x i s)) ≤ 1 := by
  cases s
  · simp [back]
  have u := WilsonFree.step_len (back x i true) i
  rw [show step (back x i true) i = x by simp [step,back],dist_comm] at u
  exact u

variable {x : Site N} {U V : Field N}
    (same : ∀ y, Near x y → ∀ i, U (y,i) = V (y,i))

include same
theorem leaf_local (i j : Axis) (s t : Bool) :
    leaf U x i j s t = leaf V x i j s t := by
  let y := back x j t
  let z := back y i s
  have hy := backwards x j t
  have hz : dist (locate x) (locate z) ≤ 2 :=
    (dist_triangle _ (locate y) _).trans ((add_le_add hy (backwards y i s)).trans (by norm_num))
  have k (l : Axis) : Near x (step z l) := (dist_triangle _ (locate z) _).trans
    ((add_le_add hz (WilsonFree.step_len z l)).trans (by norm_num))
  have q : Near x y := hy.trans (by norm_num)
  have e : Near x z := hz.trans (by norm_num)
  simp only [leaf,path,face]
  simp only [same (back x j t) q,same (back (back x j t) i s) e,
    same (step (back (back x j t) i s) i) (k i),same (step (back (back x j t) i s) j) (k j)]

theorem clover_local (i : Axis) : clover U x i = clover V x i := by
  simp only [clover,leaf_local same]

theorem Y_local (p : Label) : Y β U x p = Y β V x p := by
  rw [Y,Y,clover_local same,clover_local same]

#print axioms Y_local
end YMCS.Torus.ParityClover.Bare
end
