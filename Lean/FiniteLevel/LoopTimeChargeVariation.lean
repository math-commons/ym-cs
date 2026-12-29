import LoopTimeChargeEntries
/-!
# Infinitesimal conjugation of a highest-weight coefficient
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {q : ℂ} (h : q * conj q = 1)

def firstVar (q : ℂ) (U : SU) :=
  q*U.val 1 0 + conj q*U.val 0 1

def secondVar (q : ℂ) (U : SU) :=
  q*(U.val 1 1-U.val 0 0)

def test (m : ℕ) (U : SU) := U.val 0 0 ^ m * U.val 0 1

def variation (q : ℂ) (m : ℕ) (U : SU) :=
  m * U.val 0 0 ^ (m-1) * firstVar q U * U.val 0 1 + U.val 0 0 ^ m * secondVar q U

lemma orbit_cont (U : SU) : Continuous (fun g => conjugate g U) := by
  unfold conjugate
  fun_prop

lemma rotate_test (m : ℕ) (U : SU) :
    Jet (fun t g => test m (conjugate (turnBy h t) (conjugate g U)))
      (fun g => variation q m (conjugate g U)) := by
  have a := orbit_cont U
  have d (i j : Color) := a.subtype_val.matrix_elem i j
  have b : Jet (fun t g => (conjugate (turnBy h t) (conjugate g U)).val 0 0)
      (fun g => firstVar q (conjugate g U)) := by
    simp_rw [entry00]
    exact quadratic_jet (d 0 0)
      ((continuous_const.mul (d 1 0)).add (continuous_const.mul (d 0 1))) (d 1 1)
  have c : Jet (fun t g => (conjugate (turnBy h t) (conjugate g U)).val 0 1)
      (fun g => secondVar q (conjugate g U)) := by
    simp_rw [entry01]
    exact quadratic_jet (d 0 1) (continuous_const.mul ((d 1 1).sub (d 0 0)))
      (continuous_const.mul (d 1 0))
  have r := (b.pow m).mul c
  simpa only [entry00,entry01,quadratic,Real.sin_zero,Real.cos_zero,Complex.ofReal_zero,
    Complex.ofReal_one,zero_mul,one_mul,one_pow,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    test,variation] using r

end Charge

#print axioms Charge.orbit_cont
#print axioms Charge.rotate_test

end YMCS.Torus.WilsonLoop.Time
