import RepeatPerturb
import RepeatSchur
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
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open WilsonBall
def width := 1/(100*rowBill)
lemma width_pos : 0 < width := by have := rowBill_pos; unfold width; positivity

lemma perturb_small (h : Close width U) : ‖dirac U - dirac (1:Field M)‖ ≤ 1/100 := by
  have v := siteBill_pos
  have w := width_pos
  have e : (siteBill * exp 1 * width) * RootCount.price 4 1 0 = 1/100 := by
    rw [mul_right_comm,← rowBill,width]
    have a := rowBill_pos
    field_simp
  have b (x : State M) := (mul_le_mul_of_nonneg_left
    (site_shell (by norm_num : (0:ℝ)<1) x) (by positivity : 0 ≤ siteBill * exp 1 * width)).trans_eq e
  apply schur_norm _ (by norm_num)
  · intro i
    refine (sum_le_sum fun j _ => both_rows h w.le i j).trans ?_
    rw [← mul_sum]
    exact b i
  · intro j
    refine (sum_le_sum fun i _ => both_rows h w.le i j).trans ?_
    simpa only [dist_comm (site j),mul_sum] using b j

def scale (U : Field M) := (1/5:ℝ) • dirac U
def residual (U : Field M) := 1 - (scale U)ᴴ * scale U
def ratio : ℝ := 99/100
lemma ratio_pos : 0 < ratio := by unfold ratio; norm_num
lemma ratio_lt : ratio < 1 := by unfold ratio; norm_num

set_option maxHeartbeats 580000 in
lemma contraction (h : Close width U) : ‖residual U‖ ≤ ratio := by
  have v : ‖scale U - WilsonFree.free M‖ ≤ 1/500 := by
    rw [scale,WilsonFree.free,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    linarith only [perturb_small h]
  have p : ‖scale U‖ ≤ 2 := by
    linarith only [v,bounded M,norm_sub_norm_le (scale U) (WilsonFree.free M)]
  have d := SpectralGap.dirac (WilsonFree.free M) (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)
    (bounded M) WilsonFree.lower
  have ns (A : Kernel M) : ‖Aᴴ‖ = ‖A‖ := norm_star A
  have x := (norm_mul_le (scale U - WilsonFree.free M)ᴴ (scale U)).trans
    (mul_le_mul ((ns (scale U - WilsonFree.free M)).le.trans v) p
      (norm_nonneg _) (by norm_num))
  have y := (norm_mul_le (WilsonFree.free M)ᴴ (scale U - WilsonFree.free M)).trans
    (mul_le_mul ((ns (WilsonFree.free M)).le.trans (bounded M)) v
      (norm_nonneg _) (by norm_num))
  rw [show residual U = 1 - (WilsonFree.free M)ᴴ * WilsonFree.free M -
      ((scale U - WilsonFree.free M)ᴴ * scale U + (WilsonFree.free M)ᴴ * (scale U - WilsonFree.free M)) by
    rw [residual,conjTranspose_sub,sub_mul,mul_sub]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add d ((norm_add_le _ _).trans
    (add_le_add x y))).trans (by unfold ratio; norm_num))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
