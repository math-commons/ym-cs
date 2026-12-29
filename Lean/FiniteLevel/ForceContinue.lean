import ForceCost
/-!
# Exact continuation of one oriented face at a complex color angle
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}
variable {R : ℝ} {w : ℂ}

lemma shifted_explicit (z : ℂ) (A : SU) :
    shiftedHalf z A = Complex.cosh z * shiftedHalf 0 A +
      Complex.I * Complex.sinh z * ((A.val 0 0).im:ℂ) := by
  have v : A.val 1 1 = A.val 0 0 - 2 * Complex.I * ((A.val 0 0).im:ℂ) := by
    rw [(quaternion A).1]
    apply Complex.ext <;> simp
    ring
  simp only [shiftedHalf,v,neg_zero,Complex.exp_zero,Complex.cosh,Complex.sinh]
  ring

lemma spot_explicit (s : Sample N) (i : Plane.Edge N) (a : src i = x ∨ dst i = x) (z : ℂ) :
    Charge.spot e x z s 0 i = Complex.cosh z * Charge.spot e x 0 s 0 i +
      Complex.I * Complex.sinh z * (flux e x i s:ℂ) := by
  simp only [Charge.spot,deformed,Charge.frame,follow_zero,flux]
  by_cases q : src i = x
  · simp only [if_pos q]
    exact shifted_explicit _ _
  have h := a.resolve_left q
  simp only [if_neg q,if_pos h,neg_zero]
  rw [shifted_explicit (-z),Complex.cosh_neg,Complex.sinh_neg,Complex.ofReal_neg]
  ring

def edgeRatio (β : ℝ) (z : ℂ) (s : Sample N) (i : Plane.Edge N) :=
  Complex.exp (β * (Charge.spot e x z s 0 i - Charge.spot e x 0 s 0 i))

lemma adjusted_eq (d : NoSelf N) (s : Sample N) (i : Plane.Edge N)
    (a : src i = x ∨ dst i = x) (β : ℝ) (w : ℂ) :
    adjusted e x β w i s = edgeRatio e x β (wick β w) s i * Complex.exp (-drift β w) := by
  rw [adjusted,edgeRatio,← Complex.exp_add,spot_explicit e x s i a,spot_zero e d]
  apply congrArg Complex.exp
  simp only [bentExp,drift,speed,Complex.ofReal_sub,Complex.ofReal_one]
  ring

#print axioms shifted_explicit
#print axioms spot_explicit
#print axioms adjusted_eq

end Pulse
end YMCS.Torus.WilsonLoop.Time
