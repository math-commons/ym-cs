import LevelMicroRelative
/-!
# Local change of the two spin hops including the seam
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Micro
open Matrix Colour YMCS.Torus.WilsonFree Forest.WilsonBall
open YMCS.Ward.Path YMCS.LatticePaths YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpatialCost
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Matrix ι ι ℂ} {K D r b δ ε t η ρ β : ℝ} {a : ι → ℝ}
  {M : Shape} {U V : Field M} {x y o : Site M} {i j : Axis} {k m n : ℕ}
set_option maxHeartbeats 600000

def side (U : Field M) (x : Site M) (i : Axis) :=
  op.d (U (x,i)) 1 + op.d (U (x - Pi.single i 1,i)) 1

def near (U : Field M) (x : Site M) := ∑ i, side U x i

lemma side_nn (U : Field M) (x : Site M) (i : Axis) : 0 ≤ side U x i :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma near_nn (U : Field M) (x : Site M) : 0 ≤ near U x :=
  sum_nonneg fun i _ => side_nn U x i

lemma edge (U : Field M) (x : Site M) (i : Axis) :
    op.d (U (x,i)) 1 + op.d (U (x - Pi.single i 1,i)) 1 ≤ near U x :=
  single_le_sum (s:=univ) (f:=side U x) (fun j _ => side_nn U x j) (mem_univ i)

lemma shift_change (U : Field M) (x y : Site M) (a b : Color) (i : Axis) :
    ‖Torus.shift U i x y a b - Torus.shift (1:Field M) i x y a b‖ ≤ near U x ∧
    ‖Torus.shift U i x y a b - Torus.shift (1:Field M) i x y a b‖ ≤ near U y := by
  by_cases h : Torus.step x i = y
  · have e : ‖Torus.seam x i‖ = 1 := by unfold Torus.seam; split <;> simp
    rw [Torus.shift,Torus.shift,if_pos h,if_pos h,← mul_sub,norm_mul,e,one_mul]
    have p : ‖(U (x,i)).val a b - (1:SU).val a b‖ ≤ op.d (U (x,i)) 1 :=
      YMCS.SpectralRows.entryBound ((U (x,i)).val-(1:SU).val) a b
    refine ⟨p.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (edge U x i)),p.trans ?_⟩
    have f : y - (Pi.single i 1 : Site M) = x := by
      rw [← h,Torus.step,add_sub_cancel_right]
    have z := edge U y i
    rw [f] at z
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans z
  simp only [Torus.shift,if_neg h,sub_self,norm_zero]
  exact ⟨near_nn _ _,near_nn _ _⟩

#print axioms shift_change

end Micro

end YMCS.Level.PureGuard
