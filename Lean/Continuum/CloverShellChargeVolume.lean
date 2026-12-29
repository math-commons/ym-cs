import CloverShellChargeMoving
import CloverShellLarge
import BareDet
/-! Uniform exponential determinant bound used only after all three reflections. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {f : Probe} {C s : ℝ}

def tariff (k : ℤ) := 4 * k.natAbs * rowBill

lemma tariff_nn (k : ℤ) : 0 ≤ tariff k := by
  have := rowBill_pos
  unfold tariff
  positivity

theorem det_volume (k : ℤ) (U : Field N) :
    ‖determinant k U‖ ≤ Real.exp (tariff k * Forest.count N) := by
  rw [WilsonBall.det_norm]
  have b : rowBill ≤ Real.exp rowBill :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have w := (row_determinant _ (uniform_row U)).trans (pow_le_pow_left₀ rowBill_pos.le b _)
  refine (pow_le_pow_left₀ (norm_nonneg _) w k.natAbs).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,card_state,tariff]
  congr 1
  ring

lemma board_volume (r : ℕ) (h : 0 < i) :
    Forest.count (board r i) = ((2*i:ℕ):ℝ)^3 * ((r:ℝ)+1)^3 := by
  have w : 1 ≤ span r i := (show 1 ≤ 2*(r+1) by omega).trans (span_large r h)
  have a (N : Shape) : Fintype.card (Site N) = ∏ j, (N j).val := by simp [Site]
  simp [Forest.count,a,board,dim,Torus.Bridge.Chart.length,Axis,Fin.prod_univ_three,max_eq_right w]
  unfold span
  push_cast
  ring

end Unpaired

end YMCS.Marked.Shell
end
