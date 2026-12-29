import JumpStep
/-!
# The weighted drift has mean zero for every measure-preserving block involution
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
omit [SecondCountableTopology X] in
theorem antisymmetric (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cg : Continuous g) : (∫ z, A.flux g z ∂ν.prod σ) = 0 := by
  have a := Momentum.rearranged u ((A.flux_cont cg).integrable_of_hasCompactSupport
    (.of_compactSpace _))
  simp only [A.flip_flux,integral_neg] at a
  exact neg_eq_self.mp a

theorem centered (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (p : ∀ x, 0 < w x) (cg : Continuous g) :
    (∫ x, (w x : ℂ) * A.image σ w g x ∂ν) = 0 := by
  simp only [A.unweight σ p,drift]
  have c := A.antisymmetric u cg
  rw [integral_prod _ ((A.flux_cont cg).integrable_of_hasCompactSupport
    (.of_compactSpace _))] at c
  exact c

omit [SecondCountableTopology X] [SecondCountableTopology Y] [MeasurableSpace X]
  [CompactSpace X] [BorelSpace X] in
lemma pair_drift (cg : Continuous g) (x : X) (a : ℂ) :
    realPair a (A.drift σ g x) =
      ∫ y, realPair a (A.flux g (x,y)) ∂σ := by
  have c : Continuous (fun y => a * conj (A.flux g (x,y))) :=
    continuous_const.mul (continuous_star.comp
      ((A.flux_cont cg).comp (continuous_const.prodMk continuous_id)))
  rw [drift,realPair,← integral_conj,← integral_const_mul,← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
  rfl

end Update
end Jump

#print axioms Jump.Update.antisymmetric
#print axioms Jump.Update.centered
#print axioms Jump.Update.pair_drift

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
