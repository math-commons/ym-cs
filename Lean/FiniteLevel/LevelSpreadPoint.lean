import LevelSpreadTree
import LevelSpreadCell
import LevelJointHeat
/-!
# Pointwise square cost for the comparison with any coarse field
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Spread
open YMCS.Ward.Path YMCS.LatticePaths
open ScoreRows.Propagation.VacuumDensity
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.TreeQuotient (segment rev)
variable {l : ℕ+} {M : Shape} {U : Field M} {Y : Field (fine l M)}
  {x o : Site M} {i j : Axis} {p q : List Dir} {ε a b c : ℝ} {m n : ℕ}
open Schur.Estimate
variable {V : Field M} {y : Site (fine l M)}
def fac (l : ℕ+) : ℝ := (8*(l.val:ℝ))^2 + 2*(14*(l.val:ℝ))^2

def fee (l : ℕ+) := 2*(fac l)^2 * exp (1*(6*((3*l.val : ℕ):ℝ)+3))

lemma fee_nn (l : ℕ+) : 0 ≤ fee l := by unfold fee; positivity

lemma point (Y : Field (fine l M)) (V : Field M) (y : Site (fine l M)) (i : Axis) :
    op.d (Vacuum.project l M Y (y,i)) (spread l V (y,i)) ≤
      fac l * err Y (parent l M y) +
      op.d (V (parent l M y,i)) (Vacuum.predict l M Y (parent l M y,i)) := by
  let x := parent l M y
  have z := tree Y y i
  have e : op.d (spread l (straight l M Y) (y,i)) (spread l V (y,i)) ≤
      2*((14*(l.val:ℝ))^2 * err Y x) +
        op.d (V (x,i)) (Vacuum.predict l M Y (x,i)) := by
    simp only [spread]
    split
    · refine (norm_sub_rev _ _).trans_le ?_
      refine (op.triangle (V (x,i)) (Vacuum.predict l M Y (x,i)) (straight l M Y (x,i))).trans ?_
      rw [add_comm]
      exact add_le_add_left (segment_bound Y (x,i)) _
    · rw [op.zero]
      exact add_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (sq_nonneg _) (err_nn _ _))) (norm_nonneg _)
  refine (op.triangle _ (spread l (straight l M Y) (y,i)) _).trans ((add_le_add z e).trans_eq ?_)
  unfold fac x
  ring

theorem cost (Y : Field (fine l M)) (V : Field M) (y : Site (fine l M)) (i : Axis) :
    op.d (Vacuum.project l M Y (y,i)) (spread l V (y,i)) ^ 2 ≤
      fee l * Tent.charge Y (Cells.start l (parent l M y)) 1 +
      4 * defect ((V*(Vacuum.predict l M Y)⁻¹) (parent l M y,i)) := by
  let x := parent l M y
  have h := pow_le_pow_left₀ (show 0 ≤ op.d _ _ from norm_nonneg _)
    (point Y V y i) 2
  let v := V (x,i)
  let u := Vacuum.predict l M Y (x,i)
  have b : op.d v u = op.d (v*u⁻¹) 1 := by simpa using (op.right u⁻¹ v u).symm
  have bv : (op.d v u)^2 = 2 * defect (v*u⁻¹) := by rw [b]; exact wilson_norm _
  have b₀ : (err Y x)^2 = exp (1*(6*((3*l.val : ℕ):ℝ)+3)) *
      Tent.charge Y (Cells.start l x) 1 := Real.sq_sqrt
        (mul_nonneg (exp_pos _).le (Tent.charge_nn _ _ _))
  refine h.trans ?_
  change (fac l * err Y x + op.d v u)^2 ≤ fee l * Tent.charge Y (Cells.start l x) 1 +
    4 * defect (v*u⁻¹)
  calc
    _ ≤ 2*(fac l)^2*(err Y x)^2 + 2*(op.d v u)^2 := by
      nlinarith only [sq_nonneg (fac l * err Y x - op.d v u)]
    _ = _ := by rw [b₀,bv]; unfold fee; ring

#print axioms cost

end Spread

end YMCS.Level.PureGuard
