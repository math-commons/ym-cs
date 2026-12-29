import SignedThree
/-!
# A single cell of length two in the time direction
The change of log inverse purity under time doubling is nonnegative.
It bounds the three-time bend at the same spatial base.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open ConvexMesh

def timeLoss (F : Logs) (x y : ℕ) :=
  F (4,x,y)-3*F (2,x,y)+2*F (1,x,y)

lemma entropy_drop (F : Logs) (x y : ℕ) :
    timeLoss F x y = logCount F x y - (2*F (2,x,y)-F (4,x,y)) := by
  unfold timeLoss logCount
  ring

lemma doubled_cell (F : Logs) (x y : ℕ) :
    timeLoss F x y = cellDiff F (2,1,1) (2,x,y) - 2*cellDiff F (2,1,1) (1,x,y) := by
  norm_num [timeLoss,cellDiff,vol]
  ring

namespace Schedule

variable (B : Schedule) (l j : ℕ) {x y : ℕ}
open Torus.ShortTrace

theorem loss_lower (x y : ℕ) :
    2*lineBend (B.logs l j) x y ≤ timeLoss (B.logs l j) x y := by
  have a : 0 ≤ beta 1 (B.spacing j) := by
    have g := B.spacing_pos j
    unfold beta
    positivity
  have q := B.count_pos j
  have v := signed a (l:ℤ) (B.side j x).val (B.side j y).val q 0
  have w := v.middle (a:=2) (b:=3) (c:=4) (by decide) (by decide) (by decide)
  simp only [mul_zero,exp_zero,one_mul] at w
  have z : 2*B.logs l j (3,x,y) ≤ B.logs l j (2,x,y)+B.logs l j (4,x,y) := by
    rw [B.log_eq l j (by decide),B.log_eq l j (by decide),B.log_eq l j (by decide)]
    apply exp_le_exp.mp
    simp only [panelLog,Stress.leafLog,two_mul,exp_add,exp_log (strict_trace _ a _).2]
    simpa only [sq, two_mul] using w
  unfold lineBend timeLoss
  linarith only [z]

theorem loss_nonneg (x y : ℕ) : 0 ≤ timeLoss (B.logs l j) x y := by
  linarith only [B.loss_lower l j x y,(B.positive_line l j x y).2]

end Schedule

#print axioms entropy_drop
#print axioms doubled_cell
#print axioms Schedule.loss_lower
#print axioms Schedule.loss_nonneg

end FiveBox
end YMCS.Marked.FiniteLevel
