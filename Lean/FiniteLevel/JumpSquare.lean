import BathRank
/-!
# The exact Dirichlet loss in the integrated Bochner estimate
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
omit [SecondCountableTopology X] [T2Space X] in
theorem form_square (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cf : Continuous f) (cg : Continuous g) (p : ∀ x, 0 < w x) (γ : ℝ) :
    A.energy ν σ (fun x => f x - (γ:ℂ) * g x) =
    A.energy ν σ f + γ^2 * A.energy ν σ g - γ * (2 * bilinear ν w f (A.image σ w g)) := by
  let m := ν.prod σ
  have a : Integrable (fun z => A.rate z * ‖A.diff f z‖^2) m :=
    continuous_int (A.cont.mul ((A.diff_cont cf).norm.pow 2))
  have b : Integrable (fun z => A.rate z * ‖A.diff g z‖^2) m :=
    continuous_int (A.cont.mul ((A.diff_cont cg).norm.pow 2))
  have c : Integrable (fun z => A.rate z * realPair (A.diff f z) (A.diff g z)) m :=
    continuous_int (A.cross_cont cf cg)
  have t (z) : A.rate z * ‖A.diff (fun x => f x - (γ:ℂ) * g x) z‖^2 =
      A.rate z * ‖A.diff f z‖^2 + γ^2 * (A.rate z * ‖A.diff g z‖^2)
      - (2 * γ) * (A.rate z * realPair (A.diff f z) (A.diff g z)) := by
    have e : A.diff (fun x => f x - (γ:ℂ) * g x) z =
        A.diff f z - (γ:ℂ) * A.diff g z := by unfold diff; ring
    rw [e,difference,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,real_move]
    ring
  rw [A.green u cf cg p]
  unfold energy
  simp_rw [t]
  have r : Integrable (fun z => A.rate z * ‖A.diff f z‖^2 +
      γ^2 * (A.rate z * ‖A.diff g z‖^2)) m := a.add (b.const_mul _)
  rw [integral_sub r (c.const_mul (2*γ)),
    integral_add a (b.const_mul (γ^2)),integral_const_mul,integral_const_mul]
  ring

theorem poisson_square (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cw : Continuous w) (p : ∀ x, 0 < w x) (cf : Continuous f) (cg : Continuous g)
    (γ : ℝ) :
    (∫ x, w x ∂ν) * A.energy ν σ f +
      γ * (A.residual ν σ w f g + A.defect ν σ w γ g) =
    γ * spread ν w f + (∫ x, w x ∂ν) * A.energy ν σ (fun x => f x - (γ:ℂ) * g x) := by
  rw [A.form_square u cf cg p γ,residual,defect,
    centered_expansion cw cf (A.image_cont cw p cg) (A.centered u p cg)]
  ring

end Update
end Jump

#print axioms Jump.Update.form_square
#print axioms Jump.Update.poisson_square

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
