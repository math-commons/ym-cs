import JumpForm
/-!
# Additive residual and integrated curvature costs for an approximate Poisson solution
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Jump
open Variance
variable {Y : Type} [TopologicalSpace Y]
variable {w : X → ℝ} {f g h : X → ℂ} {γ : ℝ}

namespace Update
variable (A : Update X Y)
variable [MeasurableSpace X] [MeasurableSpace Y]
  [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {ν : Measure X} {σ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
variable [T2Space X]
def residual (ν : Measure X) (σ : Measure Y) (w : X → ℝ) (f g : X → ℂ) :=
  spread ν w (fun x => f x - A.image σ w g x)

def defect (ν : Measure X) (σ : Measure Y) (w : X → ℝ) (γ : ℝ) (g : X → ℂ) :=
  γ * (∫ x, w x ∂ν) * A.energy ν σ g - spread ν w (A.image σ w g)

theorem poisson (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cw : Continuous w) (p : ∀ x, 0 < w x) (cf : Continuous f) (cg : Continuous g)
    (γ : ℝ) :
    γ * spread ν w f ≤ (∫ x, w x ∂ν) * A.energy ν σ f +
      γ * (A.residual ν σ w f g + A.defect ν σ w γ g) := by
  have v := A.form_bound u cf cg p γ
  have i : 0 ≤ ∫ x, w x ∂ν := integral_nonneg fun x => (p x).le
  rw [residual,defect,centered_expansion cw cf (A.image_cont cw p cg) (A.centered u p cg)]
  linarith only [mul_le_mul_of_nonneg_left v i]

omit [T2Space X] in
theorem centered_norm (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cg : Continuous g) (p : ∀ x, 0 < w x) :
    spread ν w (A.image σ w g) =
      (∫ x, w x ∂ν) * ∫ x, w x * ‖A.image σ w g x‖^2 ∂ν := by
  rw [spread,A.centered u p cg,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]

theorem integrated (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cw : Continuous w) (p : ∀ x, 0 < w x) (cf : Continuous f) (cg : Continuous g)
    (hγ : 0 < γ) (curve : γ * A.energy ν σ g ≤ ∫ x, w x * ‖A.image σ w g x‖^2 ∂ν)
    {e : ℝ} (err : A.residual ν σ w f g ≤ e) :
    spread ν w f ≤ (∫ x, w x ∂ν) * A.energy ν σ f / γ + e := by
  have i : 0 ≤ ∫ x, w x ∂ν := integral_nonneg fun x => (p x).le
  have a : A.defect ν σ w γ g ≤ 0 := by
    rw [defect,A.centered_norm u cg p]
    linarith only [mul_le_mul_of_nonneg_left curve i]
  rw [← sub_le_iff_le_add,le_div_iff₀ hγ]
  linarith only [A.poisson u cw p cf cg γ,mul_le_mul_of_nonneg_left a hγ.le,
    mul_le_mul_of_nonneg_left err hγ.le]

end Update
end Jump

#print axioms Jump.Update.poisson
#print axioms Jump.Update.centered_norm
#print axioms Jump.Update.integrated

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
