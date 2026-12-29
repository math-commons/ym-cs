import ForwardProjection
import ProfileReserve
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
open YMCS.TreeQuotient (segment rev)

open YMCS.Ward.Path YMCS.HighForm.Series
variable {α δ L ε : ℝ}

/-- An inverse on a product of balls using precisely the two row
estimates used for the high form. The scale t is allowed to tend to
zero. The physical radius of the product is δ. -/
theorem reverse_whiten {P : Space2 l M → ℝ} {Z : Form P}
    (h : Moment (anchor l M) Z.op γ D)
    (j : Moment (anchor l M) (HighForm.root Z.symm) α L)
    (a : 0 ≤ γ) (b : 0 ≤ α) (p : 0 < t) (z : 0 ≤ L)
    (m : 0 ≤ ε) (w : D*(L*ε) ≤ δ) (Y : Space2 l M) (v : ∀ i, ‖Y i‖ ≤ ε) :
    ∃ X ∈ Window.balls l M (δ/t), offset Z t X = Y := by
  let R := HighForm.root Z.symm
  let A := Z.op (R Y)
  have d (i : Free l M) : ‖R Y i‖ ≤ L*ε := by
    refine j i Y _ fun k => (v k).trans (le_mul_of_one_le_left m ?_)
    exact one_le_exp_iff.mpr (mul_nonneg b dist_nonneg)
  have e (i : Free l M) : ‖A i‖ ≤ δ := by
    refine le_trans (h i (R Y) (L*ε) ?_) w
    exact fun k => (d k).trans (le_mul_of_one_le_left (mul_nonneg z m)
      (one_le_exp_iff.mpr (mul_nonneg a dist_nonneg)))
  refine ⟨(t⁻¹ • A).ofLp,?_,?_⟩
  · intro i
    change ‖(t⁻¹ • A) i‖ ≤ _
    rw [PiLp.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (e i) p.le
  · change t • HighForm.root Z.symm (t⁻¹ • A) = Y
    rw [map_smul,smul_inv_smul₀ p.ne']
    exact HighForm.square Z.symm Z.positive Y

end
end YMCS.Torus.Vacuum.Forest
