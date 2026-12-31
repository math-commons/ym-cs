import ParityRouteTelescope
import ParityWilsonCurl
import SchurRouteLaw
/-!
# Exact Maxwell expectation for the route sum with the Wilson insertion

The bare Gaussian uses all three colors.  The comparison only needs
the joint curl law, including in the phase leg of the third cumulant.
The rescaling puts the reconstructed field in Maxwell units.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical
namespace YMCS.Curvature.Block.Route
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open Matching
variable {L : ℕ+} {β : ℝ} (r : Route (cube L) β (Schur.wilson (cube L)))

local instance measureInput {N : Shape} {c : Schur.Cov N} (s : Route N β c) :
    MeasurableSpace s.reconstruct.space := borel _

local instance borelInput {N : Shape} {c : Schur.Cov N} (s : Route N β c) :
    BorelSpace s.reconstruct.space := ⟨rfl⟩

def scaleField (L : ℕ+) (β : ℝ) : Config L →L[ℝ] Config L :=
  Real.sqrt β • ContinuousLinearMap.id ℝ _

def scaleCurl (L : ℕ+) (β : ℝ) := (curvature L).comp (scaleField L β)

theorem eval_flux {u : Flux L → ℝ} (p : Poly u) :
    r.realLaw.eval (fun A => u (scaleCurl L β A)) =
    (Average.gaussian (law L)).eval (fun A => u (curvature L A)) := by
  have g := p.continuous
  have s : Measurable (curvature L) := by
    change Measurable (fun A : Config L => fun c x a b => face (A c) x a b)
    unfold face
    fun_prop
  have j := congrArg (fun μ => ∫ z, u z ∂μ) r.curvature_law
  have k : (∫ A, u (curvature L A) ∂r.distribution) = ∫ A, u (curvature L A) ∂law L :=
    ((integral_map s.aemeasurable g.aestronglyMeasurable).symm.trans
      j).trans (integral_map s.aemeasurable g.aestronglyMeasurable)
  unfold distribution at k
  rw [integral_map r.fieldMap.continuous.measurable.aemeasurable
    (show Continuous (fun A => u (curvature L A)) from
      g.comp (curvature L).continuous).aestronglyMeasurable] at k
  exact k

theorem third_flux {h f g : Flux L → ℝ} (a : Poly h) (b : Poly f) (c : Poly g) :
    r.realLaw.third (fun A => h (scaleCurl L β A)) (fun A => f (scaleCurl L β A))
      (fun A => g (scaleCurl L β A)) =
    Jet.Response.third (law L) (fun A => h (curvature L A)) (fun A => f (curvature L A))
      (fun A => g (curvature L A)) := by
  rw [← Average.response]
  simp only [Average.third,Average.cov]
  rw [r.eval_flux (a.mul (b.mul c)),r.eval_flux (a.mul c),r.eval_flux (a.mul b),
    r.eval_flux (b.mul c),r.eval_flux a,r.eval_flux b,r.eval_flux c]

theorem wilson_third {f g : Flux L → ℝ} (b : Poly f) (c : Poly g) :
    r.realLaw.third (fun A => Wilson.quadratic (cube L) (scaleField L β A))
      (fun A => f (scaleCurl L β A)) (fun A => g (scaleCurl L β A)) =
    Jet.Response.third (law L) (Wilson.quadratic (cube L)) (fun A => f (curvature L A))
      (fun A => g (curvature L A)) := by
  obtain ⟨H,a,e⟩ := Wilson.flux_form L
  simp only [e,show Wilson.quadratic (cube L) = fun A => H (curvature L A) from funext e]
  exact r.third_flux a b c

theorem wilson_sum {f g : Flux L → ℝ} (b : Poly f) (c : Poly g) :
    let q := r.ledger (ResponseState.start ((Wilson.quadratic_poly (cube L)).pull
      (scaleField L β)) (b.pull (scaleCurl L β)) (c.pull (scaleCurl L β)))
    Jet.Response.third (law L) (Wilson.quadratic (cube L)) (fun A => f (curvature L A))
      (fun A => g (curvature L A)) = q.1.sum + q.2 :=
  (r.wilson_third b c).symm.trans (r.third_sum _ _ _)

#print axioms eval_flux
#print axioms third_flux
#print axioms wilson_third
#print axioms wilson_sum
end YMCS.Curvature.Block.Route
end
