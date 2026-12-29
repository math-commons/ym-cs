import LocalJetJoint
/-!
# Additive constants disappear from a complex tilted covariance
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.MarkedIntegral MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {W A B : Ω → ℂ}

theorem connected_shift (a : Bounded A) (b : Bounded B)
    (nz : (∫ x, W x ∂ν) ≠ 0) (c d : ℂ) :
    connected ν W (fun x => A x + c) (fun x => B x + d) = connected ν W A B := by
  let Z := TiltProduct.law ν W
  have zi : Integrable Z ν := by
    have wi : Integrable W ν := by
      by_contra k
      exact nz (integral_undef k)
    exact wi.div_const _
  have eq : (∫ X, Z X ∂ν) = 1 := by
    unfold Z TiltProduct.law
    rw [integral_div,div_self nz]
  have prod (x : Ω) : Z x * ((A x + c) * (B x + d)) =
      Z x * A x * B x + Z x * A x * d + Z x * B x * c + Z x * (c*d) := by ring
  have ai := times zi a
  have bi := times zi b
  have ab := times ai b
  have left := ai.mul_const d
  have right := bi.mul_const c
  unfold connected tiltMean
  change (∫ x, Z x * ((A x + c)*(B x + d)) ∂ν) -
    (∫ x, Z x * (A x + c) ∂ν) * (∫ x, Z x * (B x + d) ∂ν) =
      (∫ x, Z x * (A x * B x) ∂ν) - (∫ x, Z x * A x ∂ν) * (∫ x, Z x * B x ∂ν)
  simp only [prod]
  simp only [mul_add]
  have sum : Integrable (fun x => Z x * A x * B x + Z x * A x * d) ν := ab.add left
  have sum' : Integrable (fun x => Z x * A x * B x + Z x * A x * d + Z x * B x * c) ν :=
    sum.add right
  rw [integral_add sum' (zi.mul_const _),
    integral_add sum right, integral_add ab left, integral_add ai (zi.mul_const _),
    integral_add bi (zi.mul_const _)]
  simp only [integral_mul_const,eq,← mul_assoc]
  ring

#print axioms connected_shift

end YMCS.Curvature.Jet
