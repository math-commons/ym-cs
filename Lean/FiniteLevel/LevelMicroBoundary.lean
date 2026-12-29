import LevelMicroBlocks
/-!
# Uniform control of bonds crossing a partition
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
open ScoreRows.Propagation.VacuumDensity
variable {N : ℕ} [NeZero N] {z : ZMod N}
theorem count_cut (hm : 0 < m) (i : Axis) (wide : m ≤ (M i).val) :
    (m:ℝ) * ∑ x : Site M, (cut m (x i):ℝ) ≤ 2*Forest.count M := by
  have e : (∑ x : Site M, height m (x i+1)) = ∑ x : Site M, height m (x i) := by
    simpa [Equiv.addRight] using Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Site M))
      (fun x => height m (x i))
  have g := sum_le_sum (s:=univ) fun (x : Site M) _ => boundary hm wide (x i)
  rw [sum_add_distrib,sum_add_distrib,e,add_le_add_iff_right,← mul_sum,
    sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card _)] at g
  unfold Forest.count
  exact_mod_cast g

theorem all_cut (hm : 0 < m) (wide : ∀ i, m ≤ (M i).val) :
    (m:ℝ) * (∑ x : Site M, ∑ i, (cut m (x i):ℝ)) ≤ 6*Forest.count M := by
  rw [sum_comm,mul_sum]
  refine (sum_le_sum fun i _ => count_cut hm i (wide i)).trans_eq ?_
  norm_num [Axis]
  ring

#print axioms all_cut

end Micro

end YMCS.Level.PureGuard
