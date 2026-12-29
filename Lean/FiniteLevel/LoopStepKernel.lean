import LoopStepOccupancy
/-!
# Positive feature for the one-step polynomial comparison
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Fan
open scoped InnerProductSpace
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K B : X → X → ℝ} {a : X → ℝ} {φ ψ : X → E}

/-- The mixed kernel for a scalar polynomial and its feature derivatives.
The last line collects all strictly positive derivative orders in B. -/
structure DerivativeGram (K B : X → X → ℝ) (a : X → ℝ) (φ ψ : X → E) : Prop where
  base : ∀ x y, ⟪φ x,φ y⟫_ℝ = K x y
  left : ∀ x y, ⟪ψ x,φ y⟫_ℝ = a y * K x y
  right : ∀ x y, ⟪φ x,ψ y⟫_ℝ = a x * K x y
  both : ∀ x y, ⟪ψ x,ψ y⟫_ℝ = (a x*a y+B x y)*K x y

lemma DerivativeGram.feature (g : DerivativeGram K B a φ ψ) (x y : X) :
    ⟪ψ x - a x • φ x,ψ y - a y • φ y⟫_ℝ =
      (B x y - (a x-a y)^2)*K x y := by
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,g.base,g.left,g.right,g.both]
  ring

theorem DerivativeGram.positive (g : DerivativeGram K B a φ ψ)
    {ι : Type*} [Fintype ι] (s : ι → X) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * (c j * ((B (s i) (s j) -
      (a (s i)-a (s j))^2)*K (s i) (s j))) := by
  let v i := c i • (ψ (s i) - a (s i) • φ (s i))
  have h := real_inner_self_nonneg (x := ∑ i,v i)
  rw [sum_inner] at h
  simpa only [inner_sum,v,real_inner_smul_left,real_inner_smul_right,g.feature,mul_left_comm]
    using h

end Fan

end Step

#print axioms Step.Fan.DerivativeGram.feature
#print axioms Step.Fan.DerivativeGram.positive

end YMCS.Torus.WilsonLoop.Time
