import BareDet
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

def Close (ε : ℝ) (U : Field M) := ∀ e, op.d (U e) 1 ≤ ε

lemma shift_diff (h : Close ε U) (p : 0 ≤ ε) (i : Axis)
    (x y : Site M) (a b : Color) :
    ‖Torus.shift U i x y a b - Torus.shift 1 i x y a b‖ ≤ ε := by
  unfold Torus.shift
  split
  · have e : ‖seam x i‖ = 1 := by unfold seam; split <;> simp
    rw [← mul_sub,norm_mul,e,one_mul]
    exact (SpectralRows.entryBound ((U (x,i)).val - (1:SU).val) a b).trans (h _)
  · simpa using p

lemma diff_site (h : Close ε U) (p : 0 ≤ ε) (x y : State M) :
    ‖(dirac U - dirac (1:Field M)) x y‖ ≤ siteBill*ε := by
  have b : spins x.2.2 y.2.2 ≤ ∑ s : Spin, ∑ t : Spin, spins s t :=
    (single_le_sum (s := univ) (f := spins x.2.2) (fun _ _ => spins_nn ..) (mem_univ y.2.2)).trans
      (single_le_sum (f := fun s => ∑ t, spins s t) (fun s _ =>
        sum_nonneg fun t _ => spins_nn s t) (mem_univ x.2.2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (b.trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))) p)
  simp only [Matrix.sub_apply,dirac,of_apply,sub_sub_sub_cancel_left,
    spins,sum_mul]
  rw [norm_sub_rev,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [hop,hop,add_sub_add_comm,← mul_sub,← mul_sub,← star_sub,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (shift_diff h p i x.1 y.1 x.2.1 y.2.1) (norm_nonneg _)
  · rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_left (shift_diff h p i y.1 x.1 y.2.1 x.2.1) (norm_nonneg _)

lemma both_rows (h : Close ε U) (p : 0 ≤ ε) (x y : State M) :
    ‖(dirac U - dirac (1:Field M)) x y‖ ≤
    (siteBill * exp 1 * ε) * exp (-1 * dist (site x) (site y)) := by
  have v := siteBill_pos
  by_cases q : 1 < dist (site x) (site y)
  · rw [Matrix.sub_apply,range_dirac U x y q,range_dirac 1 x y q,sub_zero,norm_zero]
    positivity
  rw [mul_right_comm _ (exp 1),mul_assoc,← Real.exp_add]
  exact (diff_site h p x y).trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (by linarith)))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
