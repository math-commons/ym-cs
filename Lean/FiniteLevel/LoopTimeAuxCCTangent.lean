import LoopTimeAuxCCPair
/-!
# Discrete tangent bound at arbitrary rates, including zero eigenvalues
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

lemma pow_tangent {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (j : ℕ) :
    j * y^(j-1) * (x-y) ≤ x^j - y^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have c : 0 ≤ (x^j - y^j) * (x-y) := by
      rcases le_total y x with h|h
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ b h j)) (sub_nonneg.mpr h)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ a h j))
        (sub_nonpos.mpr h)
    rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ x,pow_succ y j]
    cases j with
    | zero => simp
    | succ r =>
      rw [Nat.succ_sub_one] at ih
      rw [pow_succ y r] at c ih ⊢
      nlinarith only [c,mul_le_mul_of_nonneg_right ih b]

end Aux
end Charge

#print axioms Charge.Aux.pow_tangent

end YMCS.Torus.WilsonLoop.Time
