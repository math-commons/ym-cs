import ParitySignProduct
import ParityFullThird
/-!
# Integrability of the product of the phase and a quadratic defect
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
open YMCS.Conditioned

theorem phase_poly (K : ι → ι → ℝ) : Poly (phase K) := by
  have e (i : ι) (b : Axis) : Poly (fun z : Noise => z i b) :=
    .lin ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Axis => ℝ) b).comp
      (PiLp.proj 2 (𝕜:=ℝ) (fun _ : ι => Colour.Triple) i))
  exact Poly.sum _ _ fun i _ => Poly.sum _ _ fun b _ =>
    Poly.sum _ _ fun j _ => ((e i b).mul (e j b)).mul (.const (K i j))

theorem product_moment (K : ι → ι → ℝ) {f : Noise → ℝ} (p : Poly f) :
    Integrable (fun X : ι → Colour.Triple =>
      phase K (WithLp.toLp 2 X) * f (WithLp.toLp 2 X)) (full ι Colour.Triple) :=
  full_integrable ((phase_poly K).mul p)

#print axioms phase_poly
#print axioms product_moment
end Signs
end YMCS.Curvature.Block.Matching
end
