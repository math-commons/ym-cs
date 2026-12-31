import ParityMovingNormalized
import JetOddResponse
/-!
# Three Gaussian covariances at the origin
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace YMCS.Curvature.Jet
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℝ → Ω → ℝ} {x y : Ω → ℝ}

variable [IsFiniteMeasure μ]

theorem BoundedRay.integrable (a : BoundedRay μ f x) : Integrable x μ := by
  obtain ⟨C,c⟩ := a.bounded
  have e : f 0 =ᵐ[μ] x := by
    filter_upwards [a.converges] with ω u
    by_contra g
    exact (u.eventually (eventually_ne_nhds (Ne.symm g))).self_of_nhds rfl
  refine Integrable.congr (f:=f 0) ?_ e
  refine (integrable_const C).mono' a.measurable.self_of_nhds c.self_of_nhds

variable {a b h d e q : Ω → ℝ}
    {A B H D E Q : ℝ → Ω → ℝ}

theorem connected_cov (p : BoundedRay μ A a) (r : BoundedRay μ B b)
    (s : BoundedRay μ H h) (u : BoundedRay μ D d) (v : BoundedRay μ E e)
    (w : BoundedRay μ Q q) :
    connectedFour μ a b h d e q (∫ X, d X ∂μ) (∫ X, e X ∂μ) =
      Response.cov μ q (fun X => a X * b X) +
      Response.cov μ d (fun X => h X * b X) +
      Response.cov μ e (fun X => h X * a X) := by
  have k : (fun X => h X * (a X * e X + d X * b X) + q X * (a X * b X)) =
      fun X => (e X * (h X * a X) + d X * (h X * b X)) + q X * (a X * b X) := by
    funext X
    ring
  have i := (v.mul (s.mul p)).integrable
  have j := (u.mul (s.mul r)).integrable
  have l := (w.mul (p.mul r)).integrable
  have z : Integrable (fun X => e X * (h X * a X) + d X * (h X * b X)) μ := i.add j
  rw [connectedFour,k,integral_add z l,integral_add i j]
  unfold Response.cov
  ring

#print axioms BoundedRay.integrable
#print axioms connected_cov
end YMCS.Curvature.Jet
end
