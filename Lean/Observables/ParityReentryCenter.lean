import ParityReferenceScale
/-!
# Removing the three irrelevant Gaussian constants

Only the phase and two phase-mark covariances are changed. The
mixed pair is already normalized by the identity subtraction.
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

theorem cov_centered (a : Poly f) (b : Poly h) (r : ℝ) :
    μ.cov (fun x => h x - r) f = μ.cov h f := by
  rw [cov_flip,μ.cov_center a b,cov_flip]

theorem third_centered (a : Poly h) (b : Poly f) (c : Poly g) (r : ℝ) :
    μ.third (fun x => h x - r) f g = μ.third h f g := by
  rw [third,third,μ.cov_centered (b.mul c) a,μ.cov_centered c a,μ.cov_centered b a]
end Average

namespace ResponseState
variable (u : ResponseState E)

def recenter : ResponseState E where
  H y := u.H y - u.H 0
  X := u.X
  Y := u.Y
  XY := u.XY
  HX y := u.HX y - u.HX 0
  HY y := u.HY y - u.HY 0
  HXY := u.HXY
  h := u.h.sub (.const _)
  x := u.x
  y := u.y
  xy := u.xy
  hx := u.hx.sub (.const _)
  hy := u.hy.sub (.const _)
  hxy := u.hxy

theorem recenter_response (μ : Average E) :
    u.recenter.response μ = u.response μ := by
  simp only [response,recenter,μ.third_centered u.h u.x u.y,μ.cov_centered u.xy u.h,
    μ.cov_center u.x u.hy,μ.cov_center u.y u.hx]

def physical (a : ℝ) := (u.normalized a).recenter

theorem physical_response (μ : Average E) (a : ℝ) :
    (u.physical a).response μ = a^2 * u.response μ := by
  rw [physical,recenter_response,normalized_response]

#print axioms Average.third_centered
#print axioms recenter_response
#print axioms physical_response
end ResponseState
end YMCS.Curvature.Block.Matching
end
