import ParityStateScale
/-!
# Recenter clover marks and express their response in physical units
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Average
variable (μ : Average E) {h f g : E → ℝ}

theorem third_center_right (a : Poly h) (b : Poly f) (c : Poly g) (r : ℝ) :
    μ.third h f (fun x => g x - r) = μ.third h f g := by
  rw [third,third,μ.cov_center a c,μ.sub c (.const r),μ.const]
  have e : (fun x => f x * (g x - r)) = (fun x => f x * g x - r * f x) :=
    funext fun x => by ring
  rw [e]
  have k := b.mul c
  have w := (Poly.const r).mul b
  have d : (fun x => h x * (f x * g x - r * f x)) =
      (fun x => h x * (f x * g x) - r * (h x * f x)) := funext fun x => by ring
  simp only [cov,d,μ.sub k w,μ.sub (a.mul k) ((Poly.const r).mul (a.mul b)),μ.scale]
  ring

theorem third_center_marks (a : Poly h) (b : Poly f) (c : Poly g) (r s : ℝ) :
    μ.third h (fun x => f x - r) (fun x => g x - s) = μ.third h f g := by
  rw [μ.third_center_right a (b.sub (.const r)) c,μ.swap,
    μ.third_center_right a c b,μ.swap]

lemma rescale_right (h f : E → ℝ) (r : ℝ) :
    μ.cov h (fun x => r * f x) = r * μ.cov h f := by
  simpa only [one_mul] using μ.cov_scale_both h f 1 r

theorem rescale_third (h f g : E → ℝ) (r : ℝ) :
    μ.third h (fun x => r*f x) (fun x => r*g x) = r^2 * μ.third h f g := by
  simpa only [sq,one_mul] using μ.third_scale_all h f g 1 r r
end Average

namespace ResponseState
variable (u : ResponseState E)

def normalized (a : ℝ) : ResponseState E where
  H := u.H
  X y := a * (u.X y - u.X 0)
  Y y := a * (u.Y y - u.Y 0)
  XY y := a^2 * u.XY y
  HX y := a * u.HX y
  HY y := a * u.HY y
  HXY y := a^2 * u.HXY y
  h := u.h
  x := (Poly.const a).mul (u.x.sub (.const _))
  y := (Poly.const a).mul (u.y.sub (.const _))
  xy := (Poly.const _).mul u.xy
  hx := (Poly.const _).mul u.hx
  hy := (Poly.const _).mul u.hy
  hxy := (Poly.const _).mul u.hxy

theorem normalized_response (μ : Average E) (a : ℝ) :
    (u.normalized a).response μ = a^2 * u.response μ := by
  simp only [response,normalized,μ.rescale_third,μ.third_center_marks u.h u.x u.y,
    μ.cov_scale_both,μ.rescale_right,μ.scale]
  rw [μ.cov_flip _ u.HY,μ.cov_center u.hy u.x,μ.cov_flip _ u.HX,
    μ.cov_center u.hx u.y,μ.cov_flip u.HY,μ.cov_flip u.HX]
  ring

#print axioms Average.third_center_marks
#print axioms normalized_response
end ResponseState
end YMCS.Curvature.Block.Matching
end
