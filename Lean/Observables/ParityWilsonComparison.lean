import ParityWilsonCenter
import ParityBareNormalization
/-!
# The Wilson Gaussian comparison on a finite cube

The proposed normalized Gaussian term is determined in three ways.
It is the average of the degree-six insertion, a connected third
cumulant, and the sum of conditional increments plus the remaining
coarse response on any solved route. The exact difference to the
finite interacting moment is isolated without estimating it.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus hiding face
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open Matching
variable {L : ℕ+}
open YMCS.Torus.ParityClover

def gaussianTerm (x y : Point L) :=
  ∫ A, insertion (N:=cube L) x y diagonal shear A ∂law L

theorem connected (x y : Point L) :
    gaussianTerm x y = Jet.Response.third (law L) (Wilson.quadratic (cube L))
      (mark x diagonal) (mark y shear) := by
  simp only [Jet.Response.third,Jet.Response.cov,phase_mean,shear_mean,phase_mark,
    zero_mul,mul_zero,sub_zero]
  unfold gaussianTerm insertion mark
  simp only [mul_assoc]

theorem normalized_wilson (x y : Point L) :
    gaussianTerm x y = Jet.Response.third (law L) (Wilson.quadratic (cube L))
      (fun A => tensor x diagonal (curvature L A)) (fun A => tensor y shear (curvature L A)) := by
  rw [connected]
  exact congrArg₂ (Jet.Response.third (law L) (Wilson.quadratic (cube L)))
    (funext (mark_eq x diagonal)) (funext (mark_eq y shear))

variable {β : ℝ} (r : Route (cube L) β (Schur.wilson (cube L)))

def contributions (x y : Point L) :=
  r.ledger (ResponseState.start
    ((Wilson.quadratic_poly _).pull (Route.scaleField L β))
    ((tensor_poly x diagonal).pull (Route.scaleCurl L β))
    ((tensor_poly y shear).pull (Route.scaleCurl L β)))

theorem contributions_eq (x y : Point L) :
    gaussianTerm x y = (contributions r x y).1.sum + (contributions r x y).2 :=
  (normalized_wilson x y).trans (r.wilson_sum (tensor_poly x diagonal) (tensor_poly y shear))

def comparison (g n : ℝ) (x y : Point L) := g * n^5 / 4 * gaussianTerm x y

theorem exact_difference {a g : ℝ} (m : ℕ+) (x : Fin 2 → Point L)
    (ha : 0 < a) (hg : 0 < g) (d : ℝ) :
    d^5 * (moment (N:=cube L) a (beta g a) 1 m (labels diagonal shear) x).im -
      comparison g (d/a) (x 0) (x 1) =
      g * (d/a)^5 / 4 * (scaledAverage (beta g a) (x 0) (x 1) - gaussianTerm (x 0) (x 1)) := by
  rw [normalized_scale m x ha hg d,comparison,mul_sub]

#print axioms connected
#print axioms normalized_wilson
#print axioms contributions_eq
#print axioms exact_difference
end YMCS.Curvature.Block.Clover
end
