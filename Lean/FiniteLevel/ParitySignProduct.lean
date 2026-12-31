import ParitySignBound
import ParityResponseRead
/-!
# The same covariance estimate on the product law of physical modes
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
local instance productModeMeasure : MeasurableSpace Noise := borel _
local instance productModeBorel : BorelSpace Noise := ⟨rfl⟩
variable {K : ι → ι → ℝ} {R B : ℝ} (r : 0 < R) (h : ∀ i, ∑ j, |K i j| ≤ R)
  {f : (PiLp 2 (fun _ : ι => Colour.Triple)) → ℝ} (p : Poly f) (q : QuadraticPart f)
  (bound : ∀ z, |f z| ≤ B * ‖z.ofLp‖^2)
open YMCS.Conditioned

include r h p q bound in
theorem product_bound (b : 0 ≤ B) :
    |cov (full ι Colour.Triple) (fun X => phase K (WithLp.toLp 2 X))
        (fun X => f (WithLp.toLp 2 X))| ≤ 12 * B * R := by
  have a := covariance_bound r h p q bound b
  rw [cov,full_eval_borel (fun x => phase K x * f x),full_eval_borel (phase K),
    full_eval_borel f] at a
  exact a

#print axioms product_bound
end Signs
end YMCS.Curvature.Block.Matching
end
