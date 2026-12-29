import RectFactor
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
open YMCS.HighForm Slice.Continuation YMCS.SignedCover.TiltDisk
variable (a : Rect M N)
  {A₀ : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (P : Form (Slice.bare l M τ A₀ V₀ U₀))
  (Q : Form (Slice.bare l N τ D₀ (a.copy V₀) ((a.finer l).copy U₀)))

variable {ξ : ℂ} {f₀ : Field (fine l M) → ℂ} {g₀ : Field (fine l N) → ℂ}


theorem Rect.correction (p : 0 < t) (r : 0 < R) :
    (stationaryFactor volume P t R:ℂ)^a.degree =
      (stationaryFactor volume Q t R:ℂ)*Complex.exp
        (((-(a.degree*log (LinearMap.det P.op) - log (LinearMap.det Q.op))/2:ℝ)):ℂ) := by
  rw [← a.factor_log P Q p r,← Complex.ofReal_exp,exp_sub,exp_nat_mul,
    exp_log (stationary_pos P volume p r),exp_log (stationary_pos Q volume p r),
    Complex.ofReal_div,Complex.ofReal_pow]
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (stationary_pos Q volume p r).ne')).symm

theorem Rect.packet_eq (q : ∀ x, Q.op (a.diagonalMap l x) = a.diagonalMap l (P.op x))
    (p : 0 < t) (r : 0 < R) (x : Modes l M) {h : ℂ}
    (old : (f₀ (Comparison.displaced P t x))^a.degree =
      g₀ ((a.finer l).copy (Comparison.displaced P t x))*ξ*Complex.exp h) :
    (signedPacket P f₀ t R x)^a.degree = signedPacket Q g₀ t R (x ∘ a.slot)*ξ*
      Complex.exp (((-(a.degree*log (LinearMap.det P.op) - log (LinearMap.det Q.op))/2:ℝ):ℂ)+h) := by
  rw [signed_value,signed_value,a.diagonal P Q q]
  have d : (a.diagonalMap l (Slice.offset P t x)).ofLp =
      (Slice.offset P t x).ofLp ∘ a.slot := rfl
  unfold Comparison.displaced at old ⊢
  rw [a.diagonal P Q q,d,a.displace,show cancelGaussian (x ∘ a.slot) =
    cancelGaussian x ∘ a.slot from rfl,a.factors,Complex.ofReal_pow,mul_pow,mul_pow,
    a.correction P Q p r,old,Complex.exp_add]
  ring

end Repeated

end
end YMCS.Torus.Vacuum.Forest
