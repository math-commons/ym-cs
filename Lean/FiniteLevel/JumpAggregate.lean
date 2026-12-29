import JumpField
/-!
# One integrated Bochner condition and one residual for a whole field of columns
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
variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [SecondCountableTopology B] {F G : B → X → ℂ}
variable [MeasurableSpace B] [BorelSpace B] {τ : Measure B} [IsFiniteMeasure τ]

theorem aggregate (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cw : Continuous w) (p : ∀ x, 0 < w x)
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (γ : ℝ) :
    γ * (∫ v, spread ν w (F v) ∂τ) ≤
      (∫ x, w x ∂ν) * (∫ v, A.energy ν σ (F v) ∂τ) +
        γ * ((∫ v, A.residual ν σ w (F v) (G v) ∂τ) +
          (∫ v, A.defect ν σ w γ (G v) ∂τ)) := by
  let H := fun v => A.image σ w (G v)
  have ch : Continuous (Function.uncurry H) := A.joint_image cw p cg
  have a : Integrable (fun v => spread ν w (F v)) τ := continuous_int (joint_spread cw cf)
  have b : Integrable (fun v => (∫ x, w x ∂ν) * A.energy ν σ (F v)) τ :=
    continuous_int (continuous_const.mul (A.joint_energy cf))
  have d : Integrable (fun v => A.residual ν σ w (F v) (G v)) τ :=
    continuous_int (joint_spread (F:=fun v x => F v x-H v x) cw (cf.sub ch))
  have e : Integrable (fun v => A.defect ν σ w γ (G v)) τ :=
    continuous_int ((continuous_const.mul (A.joint_energy cg)).sub (joint_spread cw ch))
  have i : Integrable (fun v => A.residual ν σ w (F v) (G v) + A.defect ν σ w γ (G v)) τ :=
    d.add e
  rw [← integral_const_mul,← integral_const_mul,← integral_add d e,← integral_const_mul,
    ← integral_add b (i.const_mul γ)]
  apply integral_mono (a.const_mul γ) (b.add (i.const_mul γ))
  intro v
  exact A.poisson u cw p (cf.comp (continuous_const.prodMk continuous_id))
    (cg.comp (continuous_const.prodMk continuous_id)) γ

theorem weighted (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cw : Continuous w) (p : ∀ x, 0 < w x)
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (hγ : 0 < γ) {e b : ℝ}
    (err : (∫ v, A.residual ν σ w (F v) (G v) ∂τ) ≤ e)
    (curve : (∫ v, A.defect ν σ w γ (G v) ∂τ) ≤ b) :
    (∫ v, spread ν w (F v) ∂τ) ≤
      (∫ x, w x ∂ν) * (∫ v, A.energy ν σ (F v) ∂τ) / γ + e + b := by
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add,le_div_iff₀ hγ]
  linarith only [A.aggregate (τ:=τ) u cw p cf cg γ,
    mul_le_mul_of_nonneg_left (add_le_add err curve) hγ.le]

end Update
end Jump

#print axioms Jump.Update.aggregate
#print axioms Jump.Update.weighted

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
