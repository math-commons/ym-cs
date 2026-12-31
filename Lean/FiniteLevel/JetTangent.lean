import JetVariationBound
import JetBilinear
/-!
# Linearizing the two leading mark jets

Keep the imaginary part of each actual quadratic mark separately.
Their mixed change is the only error in the principal covariance.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open Torus Torus.Vacuum Torus.Vacuum.Slice
open LocalRoot RootError
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (s : Spare P) (row : Row V (twice P s))

variable {n : ℕ} (tag : α → Option (Fin n)) {v w : α → ℂ}
  {D : α → ℝ} {ρ η : ℝ} (h : Change v w D ρ η)

open Response


def oddMark (t : α → ℂ) (i : Fin n) (X : ι → Colour.Triple) :=
  (quadField V P tag t s i X).im

def tangent (v w : α → ℂ) (i k : Fin n) :=
  cov (gaussian ι P) (lead V P tag w s i) (oddMark V P s tag v k) +
  cov (gaussian ι P) (lead V P tag w s k) (oddMark V P s tag v i)

lemma scale_cov {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) (a : ℝ) :
    cov μ f (fun t => a * g t) = a * cov μ f g := by
  have b (t) : f t * (a * g t) = a * (f t * g t) := mul_left_comm _ _ _
  simp only [cov,b,integral_const_mul]
  ring

variable (nn : ∀ a, 0 ≤ D a) (hr : 0 ≤ ρ)
include row h nn hr
set_option maxHeartbeats 700000 in
theorem linearize (q : Quiet V tag v) (r : RealPart V P tag w s) (i k : Fin n) :
    (covariance (gaussian ι P) (quadField V P tag v s i) (quadField V P tag v s k)).im =
      tangent V P s tag v w i k + η^2 * (covariance (gaussian ι P)
        (quadField V P tag (variation v w η) s i) (quadField V P tag (variation v w η) s k)).im := by
  let y := variation v w η
  have dw := (RootError.disk h hr nn).2
  have dy := variation_disk h nn hr
  have qw := quiet_projection V tag h q
  have qy := quiet_variation V tag h q
  have a (l) := quad_int V P tag w s row dw qw l
  have b (l) := quad_int V P tag y s row dy qy l
  have z (l) : quadField V P tag v s l = fun X => quadField V P tag w s l X +
      (η:ℂ)*quadField V P tag y s l X := funext (split_field V P s row tag h nn hr l)
  have u (l) : oddMark V P s tag v l = fun X => η * oddMark V P s tag y l X := by
    funext X
    simp only [oddMark,z,Complex.add_im,Complex.mul_im,r.quadratic,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,zero_add]
  have fy := MarkedIntegral.times (a i)
    (TagMoment.finite V (twice P s) tag (quad V tag y) row (quad_bound V tag y dy) (some k))
  have xg := MarkedIntegral.times (b i)
    (TagMoment.finite V (twice P s) tag (quad V tag w) row (quad_bound V tag w dw) (some k))
  rw [z i,z k,odd_tangent (a i) (a k) (b i) (b k) (square_int V P tag w s row dw qw i k)
    fy xg (square_int V P tag y s row dy qy i k) (r.quadratic i) (r.quadratic k)]
  rw [tangent,u,u,scale_cov,scale_cov,← mul_add]
  rfl

#print axioms linearize
end YMCS.Curvature.Jet
end
