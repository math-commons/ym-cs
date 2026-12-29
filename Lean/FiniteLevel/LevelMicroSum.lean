import LevelMicroEntries
/-!
# Total row variation charged twice to each link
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
def length (U : Field M) := ∑ x, ∑ i, op.d (U (x,i)) 1

lemma translate (U : Field M) (i : Axis) :
    ∑ x : Site M, op.d (U (x-Pi.single i 1,i)) 1 = ∑ x, op.d (U (x,i)) 1 :=
  Equiv.sum_comp (Equiv.subRight (Pi.single i 1 : Site M)) (fun x => op.d (U (x,i)) 1)

lemma near_total (U : Field M) : ∑ x, near U x = 2 * length U := by
  unfold near length side
  rw [sum_comm]
  simp only [sum_add_distrib,translate]
  rw [sum_comm (f:=fun x i => op.d (U (x,i)) 1)]
  ring

lemma state_total (U : Field M) :
    ∑ x : State M, near U x.1 = 8 * length U := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Color,Spin,Fintype.card_fin,
    ← mul_sum,near_total]
  norm_num
  ring

lemma near_small (sm : ∀ e, op.d (U e) 1 ≤ ε) (x : Site M) :
    near U x ≤ 6*ε := by
  refine (sum_le_sum (s:=univ) (f:=side U x) (g:=fun _ => ε+ε) (fun i _ =>
    add_le_add (sm _) (sm _))).trans_eq ?_
  norm_num [Axis]
  ring

#print axioms state_total
#print axioms near_small

end Micro

end YMCS.Level.PureGuard
