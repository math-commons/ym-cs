import ParityGaussianCarry
import JetOddResponse
/-!
# Seven entries of the local response on a common probability space
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace YMCS.Curvature.Block.Matching
open YMCS.Curvature.Jet.Response

structure ResponseFields (Ω : Type) where
  H : Ω → ℝ
  X : Ω → ℝ
  Y : Ω → ℝ
  XY : Ω → ℝ
  HX : Ω → ℝ
  HY : Ω → ℝ
  HXY : Ω → ℝ

variable {Ω : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ResponseFields.read [MeasurableSpace Ω] (u : ResponseFields Ω) (μ : Measure Ω) :=
  third μ u.H u.X u.Y + cov μ u.H u.XY + cov μ u.X u.HY + cov μ u.Y u.HX +
    ∫ x, u.HXY x ∂μ

def ResponseState.fields (u : ResponseState E) (f : Ω → E) : ResponseFields Ω :=
  ⟨u.H ∘ f,u.X ∘ f,u.Y ∘ f,u.XY ∘ f,u.HX ∘ f,u.HY ∘ f,u.HXY ∘ f⟩

#print axioms ResponseFields.read
#print axioms ResponseState.fields
end YMCS.Curvature.Block.Matching
end
