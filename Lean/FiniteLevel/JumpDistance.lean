import RayDistance
/-!
# The full Dirichlet energy is an integral of local overlap deficits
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
variable {μ : Measure X} [IsFiniteMeasure μ] (K : Kernel X Unit)
def price (μ ν : Measure X) [IsFiniteMeasure μ] (σ : Measure Y) (w : X → ℝ) :=
  (∫ z, A.rate z * K.displacement μ w z.1 (A.swap z).1 ∂ν.prod σ) / 2

theorem price_eq (cw : Continuous w) (p : ∀ x, 0 < w x) :
    (∫ v, A.energy ν σ (K.direction w v) ∂μ.prod μ) = A.price K μ ν σ w := by
  have c : Continuous (fun z : (X × X) × (X × Y) =>
      A.rate z.2 * ‖A.diff (K.direction w z.1) z.2‖^2) :=
    (A.cont.comp continuous_snd).mul
      ((A.joint_diff (K.direction_cont cw p)).norm.pow 2)
  simp only [energy,price,integral_div]
  rw [integral_integral_swap (continuous_int c)]
  simp only [diff,integral_const_mul,K.displacement_eq]

def cost (μ ν : Measure X) [IsFiniteMeasure μ] (σ : Measure Y)
    (w : X → ℝ) (γ : ℝ) (G : X × X → X → ℂ) :=
  (∫ x, w x ∂ν) * A.price K μ ν σ w / γ +
    (∫ v, A.residual ν σ w (K.direction w v) (G v) ∂μ.prod μ) +
    ∫ v, A.defect ν σ w γ (G v) ∂μ.prod μ

theorem cost_bound (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cw : Continuous w) (p : ∀ x, 0 < w x) (hγ : 0 < γ)
    {G : X × X → X → ℂ} (cg : Continuous (Function.uncurry G)) :
    K.conditional μ ν w ≤ A.cost K μ ν σ w γ G := by
  rw [cost,← A.price_eq K cw p]
  exact A.weighted u cw p (K.direction_cont cw p) cg hγ le_rfl le_rfl

end Update
end Jump

#print axioms Jump.Update.price_eq
#print axioms Jump.Update.cost_bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
