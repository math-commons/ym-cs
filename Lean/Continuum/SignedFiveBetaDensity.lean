import SignedFiveMeasuredLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Differentiation of the complex regulator in its inverse coupling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

lemma energy_positive (U : Field N) : 0 ≤ Torus.energy U :=
  sum_nonneg fun _ _ => point_pos U _

lemma density_slope (U : Field N) (β : ℝ) (k : ℤ) :
    HasDerivAt (fun b : ℝ => density b k U)
      (-((Torus.energy U:ℂ)*density β k U)) β := by
  have h := (((hasDerivAt_id' β).mul_const (Torus.energy U)).neg.exp).ofReal_comp
  simpa only [density,Torus.gauge,Pi.neg_apply,one_mul,Complex.ofReal_mul,Complex.ofReal_neg,
    neg_mul,mul_neg,mul_assoc,mul_left_comm,mul_comm] using h.mul_const (determinant k U)

def unscaled (β : ℝ) (k : ℤ) (F : Field N → ℂ) :=
  ∫ U, density β k U * F U ∂prior N

def withEnergy (F : Field N → ℂ) := fun U => (Torus.energy U:ℂ) * F U

lemma slope_bound (a : 0 < β) (k : ℤ) (U : Field N) (b : ‖F U‖ ≤ 1) :
    ‖-(density β k U * withEnergy F U)‖ ≤ Torus.energy U * ‖determinant k U‖ := by
  have h := energy_positive U
  have u : gauge β U ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg a.le h))
  simp only [norm_neg,density,withEnergy,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (gauge_pos β U).le,Real.norm_of_nonneg h]
  exact (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) u)
    (mul_le_of_le_one_right h b) (mul_nonneg h (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (mul_comm _ _)

end YMCS.Marked.Shell.LocalPhase
end
