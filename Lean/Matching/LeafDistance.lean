import BareHistory
import ScaleRatios
/-!
# The marked separation in the shortest periodic metric
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical Matrix ContDiff RealInnerProductSpace
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Curvature.Block
open YMCS.AnalyticHistory.Powers (Face)
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.CloverTail.Moments
open Vacuum Vacuum.Slice ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Variation YMCS.Ward
open YMCS.Marked.XJ.Match.Compatible.Carry
variable {m : ℕ+}

open YMCS.CloverTail.Spatial
open YMCS.AnalyticHistory.Powers (feet)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.Ward.Path (offset locate actualGrid)

lemma back_one (x : Point m) (i : Axis) (s : Bool) : sep x (back x i s) ≤ 1 := by
  cases s
  · change dist (locate x) (locate x) ≤ 1
    rw [dist_self]
    norm_num
  · let y := back x i true
    have e : y + Pi.single i 1 = x := sub_add_cancel _ _
    have h := (actualGrid (cube m)).hop y i
    change dist (locate (y + Pi.single i 1)) (locate y) ≤ 1 at h
    rwa [e] at h

lemma back_two (x : Point m) (i j : Axis) (s t : Bool) :
    sep x (back (back x i s) j t) ≤ 2 := by
  exact (tri x (back x i s) _).trans ((add_le_add (back_one x i s)
    (back_one _ j t)).trans_eq (by norm_num))

def Near (x : Point m) (i : Ix m) := sep x (feet i) ≤ 2

theorem near_leaf (x : Point m) (c : Axis) (h : Bool) (s : Corner) :
    Near x (leaf x c h s) := by
  cases h
  · exact back_two x 2 1 s.2 s.1
  · exact back_two x 0 2 s.2 s.1

lemma lost_four {x y : Point m} {a b : Ix m} (ha : Near x a) (hb : Near y b) :
    sep x y ≤ sep (feet a) (feet b) + 4 := by
  unfold Near at ha hb
  rw [symm y] at hb
  linarith only [tri x (feet a) y,tri (feet a) (feet b) y,ha,hb]

lemma distance_test (m : ℕ+) (j : ℕ) :
    (gap j : ℝ) ≤ sep (testPoints m j 0) (testPoints m j 1) := by
  let x := testPoints m j 0
  let y := testPoints m j 1
  have a : 2 * gap j ≤ count m j :=
    Nat.mul_le_mul_right (gap j) (le_trans (by decide : 2 ≤ 8) (Nat.le_mul_of_pos_right _ m.property))
  have h : gap j < count m j := by have := large m j; omega
  letI : NeZero (count m j) := ⟨(lt_of_le_of_lt (Nat.zero_le _) h).ne'⟩
  have e : (offset y x 2).natAbs = gap j := by
    unfold YMCS.Ward.Path.offset x y
    rw [← Pi.sub_apply,seam_separation,alongZ,Pi.smul_apply,stepVec,Pi.single_eq_same,
      nsmul_eq_mul,mul_one]
    change ((gap j : ZMod (count m j)).valMinAbs).natAbs = _
    rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast,Nat.mod_eq_of_lt h]
    omega
  change _ ≤ dist (locate x) (locate y)
  rw [← e]
  exact (actualGrid _).axis y x 2

theorem separated (v l : ℕ+) (u w : ℕ) :
    len l w ≤ sep (testPoints (separationIndex v l u) (meshIndex l w) 0)
      (testPoints (separationIndex v l u) (meshIndex l w) 1) := by
  refine le_trans ?_ (distance_test _ _)
  have p : 0 < l.val^w := pow_pos l.property _
  rw [len,gap,meshIndex,Nat.sub_add_cancel p]
  push_cast
  linarith [show 0 < (l.val:ℝ)^w by positivity]

#print axioms near_leaf
#print axioms lost_four
#print axioms separated

end YMCS.Torus.ParityClover.Grid.Cube
end
