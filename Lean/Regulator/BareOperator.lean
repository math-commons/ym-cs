import BareRowDet
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace WilsonBall
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ℝ}


lemma unit_shift (U : Field M) (i : Axis) (x y : Site M) (a b : Color) :
    ‖Torus.shift U i x y a b‖ ≤ 1 := by
  unfold Torus.shift
  split
  · have e : ‖seam x i‖ = 1 := by unfold seam; split <;> simp
    rw [norm_mul,e,one_mul]
    exact (YMCS.SpectralRows.entryBound _ _ _).trans_eq (compact_unit _)
  · simp

def spins (s t : Spin) :=
  ∑ i : Axis, (‖(1-gamma i) s t / 2‖ + ‖(1+gamma i) s t / 2‖)

def siteBill := 2 + ∑ s : Spin, ∑ t : Spin, spins s t

lemma spins_nn (s t : Spin) : 0 ≤ spins s t := sum_nonneg fun _ _ => by positivity

lemma siteBill_pos : 0 < siteBill :=
  add_pos_of_pos_of_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => spins_nn ..)

lemma entry_price (U : Field M) (x y : State M) : ‖dirac U x y‖ ≤ siteBill := by
  rw [dirac,of_apply,siteBill]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split <;> norm_num
  have m : spins x.2.2 y.2.2 ≤ ∑ s : Spin, ∑ t : Spin, spins s t :=
    (single_le_sum (s := univ) (f := spins x.2.2) (fun _ _ => spins_nn ..) (mem_univ y.2.2)).trans
      (single_le_sum (f := fun s => ∑ t, spins s t) (fun s _ => sum_nonneg fun t _ => spins_nn s t) (mem_univ x.2.2))
  unfold spins at m
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans m)
  intro i _
  unfold hop
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (unit_shift ..)
  · rw [norm_mul,norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) (unit_shift ..)

def rowBill := (siteBill * exp 1) * YMCS.RootCount.price 4 1 0

theorem uniform_row (U : Field M) (x : State M) : ∑ y, ‖dirac U x y‖ ≤ rowBill := by
  have v := siteBill_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (site_shell (by norm_num : (0:ℝ) < 1) x)
    (by positivity : 0 ≤ siteBill*exp 1))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases h : 1 < dist (site x) (site y)
  · rw [range_dirac U x y h,norm_zero]; positivity
  rw [mul_assoc,← Real.exp_add]
  exact (entry_price U x y).trans (le_mul_of_one_le_right v.le
    (Real.one_le_exp (by linarith)))

end WilsonBall

end
end YMCS.Torus.Vacuum.Forest
