import LinearTag
import LocalJetMatched
/-!
# A mixed tagged coefficient of the signed logarithm is the actual covariance
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.MarkedIntegral MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {W A B : Ω → ℂ}
variable {M : Type} (i j : M → ℕ) (c : M → ℂ)

def weightB (W B : Ω → ℂ) (z : ℂ) : Ω → ℂ := fun x => W x * Complex.exp (z * B x)

def tiltMean (ν : Measure Ω) (W A : Ω → ℂ) : ℂ :=
  ∫ x, TiltProduct.law ν W x * A x ∂ν

def connected (ν : Measure Ω) (W A B : Ω → ℂ) : ℂ :=
  tiltMean ν W (fun x => A x * B x) - tiltMean ν W A * tiltMean ν W B

lemma tilt_eq (ν : Measure Ω) (W A : Ω → ℂ) :
    tiltMean ν W A = (∫ x, W x * A x ∂ν)/(∫ x, W x ∂ν) := by
  simp only [tiltMean,TiltProduct.law,div_mul_eq_mul_div,integral_div]

theorem connected_derivative (w : Integrable W ν) (a : Bounded A) (b : Bounded B)
    (nz : (∫ x, W x ∂ν) ≠ 0) :
    HasDerivAt (fun z => tiltMean ν (weightB W B z) A) (connected ν W A B) 0 := by
  have e : (fun z => tiltMean ν (weightB W B z) A) =
      fun z => response ν (fun x => W x * A x) B z / response ν W B z := by
    funext z
    simp only [tilt_eq,weightB,response,mul_right_comm (W _) (Complex.exp _)]
  rw [e]
  have d := (derivative (times w a) b 0).div (derivative w b 0) (by rwa [unit])
  simp only [unit] at d
  convert d using 1
  all_goals try rfl
  simp only [connected,tilt_eq,mul_assoc]
  field_simp

def two (i j : M → ℕ) (c : M → ℂ) (m : M) : ℂ :=
  if i m = 1 ∧ j m = 1 then c m else 0

lemma discard (m : M) : ‖two i j c m‖ ≤ ‖c m‖ := by
  rw [two]
  split
  · exact le_rfl
  simp

#print axioms tilt_eq
#print axioms connected_derivative
#print axioms discard

end YMCS.Curvature.Jet
