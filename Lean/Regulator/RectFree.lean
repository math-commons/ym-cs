import RectTail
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
open YMCS.SignedCover.TiltDisk

def freeCoeff (M : Shape) :=
  star (scale (1:Field M)).det * ((↑(1/5:ℝ)):ℂ)^Fintype.card (State M)

lemma mixed_value (U : Field M) :
    (1-mixed U).det = freeCoeff M * (dirac U).det := by
  rw [mixed,sub_sub_cancel,det_mul,det_conjTranspose,freeCoeff]
  change star (scale (1:Field M)).det * (scale U).det = _
  rw [show scale U = ((↑(1/5:ℝ)):ℂ) • dirac U by rw [Complex.coe_smul]; rfl,
    det_smul,mul_assoc]

lemma free_size (M : Shape) :
    ‖freeCoeff M‖ = ((1/5:ℝ)^Fintype.card (State M))^2 * ‖(dirac (1:Field M)).det‖ := by
  rw [freeCoeff,norm_mul,norm_star,scale,← Complex.coe_smul,det_smul,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  ring

lemma free_ne (p : Close width (1:Field M)) : freeCoeff M ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [free_size]
  exact mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr (nonsingular p))

lemma free_log (p : Close width (1:Field M)) :
    2*log ‖freeCoeff M‖ =
    log ‖(1-mixed (1:Field M)).det‖ + 8*count M * log (1/5) := by
  have e : mixed (1:Field M) = residual (1:Field M) := rfl
  rw [e,log_residual p,free_size,log_mul (by positivity)
      (norm_ne_zero_iff.mpr (nonsingular p)),log_pow,log_pow,
    WilsonBall.card_state]
  push_cast
  ring

lemma Rect.free_cost (a : Rect M N) (h : Tall m M) (u : 4 ≤ m)
    (p : Close width (1:Field M)) :
    |log ‖freeCoeff N‖ - log ‖freeCoeff M ^ a.degree‖| ≤ tailCost N m := by
  have q : Close width (1:Field N) := fun i => p (a.project i.1,i.2)
  have x := (a.mixed_near h u p).at_degree (norm_one) (regular q)
  rw [norm_pow,log_pow]
  change |a.degree*log ‖(1-mixed (1:Field M)).det‖ - log ‖(1-mixed (1:Field N)).det‖| ≤ _ at x
  rw [abs_le] at x ⊢
  have r := congrArg (fun y : ℝ => a.degree*y) (free_log p)
  have s := free_log q
  rw [a.size] at s
  constructor <;> linarith only [x.1,x.2,r,s]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
