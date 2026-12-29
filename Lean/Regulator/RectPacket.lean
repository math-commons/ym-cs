import TiltRegulator
import RectArea
import DoublePacket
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
open YMCS.HighForm Slice.Continuation
variable {D₀ : Field (fine l N) → ℝ} {Z : Field (fine l N)}
    (P : Form (Slice.bare l N τ D₀ V Z)) (G : Field (fine l N) → ℂ)

theorem signed_value (t R : ℝ) (x : Modes l N) :
    signedPacket P G t R x =
      (stationaryFactor volume P t R:ℂ) * G (Comparison.displaced P t x) *
      localFactors (heat τ t) Z V (Slice.offset P t x).ofLp (cancelGaussian x) := by
  unfold signedPacket localFactors
  rw [undo,haar,center_ratio Z _ V τ t]
  simp only [ratioWeight,Comparison.displaced,common,Complex.ofReal_mul]
  ring

theorem signed_integral {W : Comparison.Window l N}
    (j : Identifies W P t R) (p : 0 < t) (d : 0 < R) (h : Admitted G) :
    W.cut.applyK (heat τ t) G V =
      ∫ x, signedPacket P G t R x ∂Conditioned.product volume R := by
  rw [absolute_raw P j p d h,← integral_const_mul]
  rfl

theorem Rect.factors (a : Rect M N) (s : ℝ) (U : Field (fine l M)) (V : Field M)
    (X : Modes l M) (f : Slice.Free l M → ℝ) :
    localFactors s ((a.finer l).copy U) (a.copy V) (X ∘ a.slot) (f ∘ a.slot) =
      localFactors s U V X f ^ a.degree := by
  simp only [localFactors,a.displace,a.kernel,a.jac,Function.comp_apply,a.replicate,mul_pow]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
