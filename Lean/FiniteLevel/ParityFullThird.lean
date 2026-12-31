import ParityEventThird
import ParityGaussianPolynomial
/-!
# Evaluating the full product on the Schur noise space

The Borel structure on the Hilbert direct sum can be given either
by its coordinates or by the norm topology.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι] {r : ℝ}
open Curvature.Jet.Response Curvature.Block.Matching
local notation "V" => PiLp 2 (fun _ : ι => E)

theorem full_integrable {f : V → ℝ} (p : Poly f) :
    Integrable (fun X => f (WithLp.toLp 2 X)) (full ι E) := by
  have k := p.integrable (stdGaussian V)
  rw [← full_standard] at k
  exact k.comp_measurable (MeasurableEquiv.toLp 2 (ι → E)).measurable

theorem full_third (a f g : V → ℝ) :
    third (full ι E) (fun X => a (WithLp.toLp 2 X))
      (fun X => f (WithLp.toLp 2 X)) (fun X => g (WithLp.toLp 2 X)) =
      third (stdGaussian V) a f g := by
  simp only [third,cov,full_eval (fun X => a X * (f X * g X)),
    full_eval (fun X => f X * g X),full_eval (fun X => a X * f X),
    full_eval (fun X => a X * g X),full_eval]

theorem full_borel
    (a f g : V → ℝ) :
    third (full ι E) (fun X => a (WithLp.toLp 2 X))
      (fun X => f (WithLp.toLp 2 X)) (fun X => g (WithLp.toLp 2 X)) =
      @third _ (borel V) (@stdGaussian V _ _ _ (borel V)) a f g := by
  rw [← BorelSpace.measurable_eq (α:=V)]
  exact full_third a f g

#print axioms full_integrable
#print axioms full_third
#print axioms full_borel
end YMCS.Conditioned
end
