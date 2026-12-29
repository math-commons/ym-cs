import JumpGreen
/-!
# A two-function Dirichlet bound with no division by the norm of the forcing term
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
def energy (ν : Measure X) (σ : Measure Y) (f : X → ℂ) :=
  (∫ z, A.rate z * ‖A.diff f z‖^2 ∂ν.prod σ) / 2

omit [MeasurableSpace X] [MeasurableSpace Y] [CompactSpace X] [CompactSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma cross_cont (cf : Continuous f) (cg : Continuous g) :
    Continuous (fun z => A.rate z * realPair (A.diff f z) (A.diff g z)) :=
  A.cont.mul (pair_cont (A.diff_cont cf) (A.diff_cont cg))

omit [SecondCountableTopology X] in
theorem form_bound (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cf : Continuous f) (cg : Continuous g) (p : ∀ x, 0 < w x) (γ : ℝ) :
    2*γ * bilinear ν w f (A.image σ w g) ≤
      A.energy ν σ f + γ^2 * A.energy ν σ g := by
  let m := ν.prod σ
  have a : Integrable (fun z => A.rate z * ‖A.diff f z‖^2) m :=
    continuous_int (A.cont.mul ((A.diff_cont cf).norm.pow 2))
  have b : Integrable (fun z => A.rate z * ‖A.diff g z‖^2) m :=
    continuous_int (A.cont.mul ((A.diff_cont cg).norm.pow 2))
  have c : Integrable (fun z => A.rate z * realPair (A.diff f z) (A.diff g z)) m :=
    continuous_int (A.cross_cont cf cg)
  have h₀ : (2*γ) * (∫ z, A.rate z * realPair (A.diff f z) (A.diff g z) ∂m) ≤
      (∫ z, A.rate z * ‖A.diff f z‖^2 ∂m) + γ^2 * (∫ z, A.rate z * ‖A.diff g z‖^2 ∂m) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add a (b.const_mul _)]
    apply integral_mono (c.const_mul _) (a.add (b.const_mul _))
    intro z
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left (young (A.diff f z) (A.diff g z) γ) (A.nn z)]
  unfold m at h₀
  rw [← A.green u cf cg p] at h₀
  unfold energy
  linarith only [h₀]

end Update
end Jump

#print axioms Jump.Update.cross_cont
#print axioms Jump.Update.form_bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
