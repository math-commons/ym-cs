import RepeatTrace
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

lemma regular (h : Close width U) : (1-residual U).det ≠ 0 := by
  rw [← log_rows _ ratio_pos.le ratio_lt (decay (contraction h))]
  exact Complex.exp_ne_zero _

lemma scalar (U : Field M) :
    ‖(1-residual U).det‖ = ((1/5:ℝ)^Fintype.card (State M) * ‖(dirac U).det‖)^2 := by
  rw [residual,sub_sub_cancel,det_mul,det_conjTranspose,norm_mul,norm_star,← sq]
  unfold scale
  rw [← Complex.coe_smul,det_smul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by norm_num)]

lemma nonsingular (h : Close width U) : (dirac U).det ≠ 0 := by
  intro p
  have a := scalar U
  rw [p,norm_zero,mul_zero,zero_pow (by decide : (2:ℕ)≠0)] at a
  exact regular h (norm_eq_zero.mp a)

lemma log_residual (h : Close width U) :
    log ‖(1-residual U).det‖ =
      2*(4*count M * log (1/5) + log ‖(dirac U).det‖) := by
  rw [scalar,Real.log_pow,Real.log_mul (by positivity)
    (norm_ne_zero_iff.mpr (nonsingular h)),Real.log_pow,WilsonBall.card_state,Nat.cast_ofNat]

lemma log_pair (h : Close width U) (k : ℤ) (β : ℝ) :
    log (paired β k U) = -(β*energy U) + (k.natAbs:ℝ) * log ‖(1-residual U).det‖ -
      8*k.natAbs*count M * log (1/5) := by
  rw [paired,gauge,WilsonBall.det_norm,Real.log_mul (exp_pos _).ne'
    (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (nonsingular h)))),
    Real.log_exp,Real.log_pow,Real.log_pow,log_residual h]
  push_cast
  ring

end Repeated

end
end YMCS.Torus.Vacuum.Forest
