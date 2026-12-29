import LevelSpreadPoint
/-!
# Shape independent square comparison of tree projection with the spread reference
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
def square (U V : Field M) := ∑ e, op.d (U e) (V e)^2

lemma square_nn (U V : Field M) : 0 ≤ square U V := sum_nonneg fun _ _ => sq_nonneg _

def price (l : ℕ+) := 1 + mult l * (fee l * Fintype.card Axis * Mixed.volume 1 * 4 + 4)

theorem price_pos (l : ℕ+) : 0 < price l := by
  have mm : 0 ≤ mult l := by unfold mult; positivity
  have fm := fee_nn l
  have vm := Mixed.volume_nonneg zero_lt_one
  unfold price
  positivity

lemma parent_sum (Y : Field (fine l M)) (V : Field M) :
    square (Vacuum.project l M Y) (spread l V) ≤ mult l *
      (fee l * Fintype.card Axis * (∑ x, Tent.charge Y (Cells.start l x) 1) +
        4*Joint.noise (V*(Vacuum.predict l M Y)⁻¹)) := by
  let f (x : Site M) (i : Axis) := fee l * Tent.charge Y (Cells.start l x) 1 +
      4 * defect ((V*(Vacuum.predict l M Y)⁻¹) (x,i))
  have fn (x : Site M) : 0 ≤ ∑ i, f x i :=
    sum_nonneg fun i _ => add_nonneg (mul_nonneg (fee_nn _) (Tent.charge_nn _ _ _))
      (mul_nonneg (by norm_num) (Forest.db _))
  rw [square,Fintype.sum_prod_type]
  refine (sum_le_sum fun y _ => sum_le_sum fun i _ => cost Y V y i).trans
    ((parent_count l fn).trans_eq ?_)
  simp only [f,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Joint.noise,
    Fintype.sum_prod_type]
  ring

theorem total (Y : Field (fine l M)) (V : Field M) :
    square (Vacuum.project l M Y) (spread l V) ≤
      price l * (energy Y + Joint.noise (V*(Vacuum.predict l M Y)⁻¹)) := by
  have mm : 0 ≤ mult l := by unfold mult; positivity
  have fm := fee_nn l
  have vm := Mixed.volume_nonneg zero_lt_one
  have en := energy_nonneg Y
  have nn : 0 ≤ Joint.noise (V*(Vacuum.predict l M Y)⁻¹) := sum_nonneg fun _ _ => Forest.db _
  refine (parent_sum Y V).trans ((mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (charge_count Y)
      (show 0 ≤ fee l * Fintype.card Axis by positivity)) _) mm).trans ?_)
  unfold price
  rw [← sub_nonneg]
  ring_nf
  positivity

#print axioms total
#print axioms price_pos

end Spread

end YMCS.Level.PureGuard
