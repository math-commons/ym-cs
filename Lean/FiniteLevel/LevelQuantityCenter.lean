import LevelQuantityEnergy
/-!
# Displacement controlled by the linear coefficient at the origin
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
theorem shift_size (w : Source.Budget ε) (h : ∀ e, bill T e ≤ ε) (hr : 0 < r)
    (hq : ‖q‖ ≤ r) (e : p + grad T q = q) : ‖q‖ ≤ 2 * ‖p + grad T 0‖ := by
  have f := Source.contract T h w.pos.le hq (by simpa using hr.le : ‖(0 : Vec ι)‖ ≤ r)
  rw [sub_zero] at f
  have y : q = (p + grad T 0) + (grad T q - grad T 0) := e.symm.trans (by abel)
  have b : ‖q‖ ≤ ‖p + grad T 0‖ + ‖grad T q - grad T 0‖ :=
    le_trans (congrArg norm y).le (norm_add_le _ _)
  nlinarith [w.top,norm_nonneg q]

#print axioms shift_size

end Quantity

end YMCS.Level.PureGuard
