import ForceEntry
/-!
# Cubic and quartic errors for the analytic action ratio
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


variable {z : ℂ}
lemma cubic (h : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z^2/2)‖ ≤ ‖z‖^3 := by
  have a := Complex.exp_bound h (n:=3) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at a
  exact a.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

lemma quartic (h : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z^2/2 + z^3/6)‖ ≤ ‖z‖^4 := by
  have a := Complex.exp_bound h (n:=4) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at a
  exact a.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

lemma sinh_error (h : ‖z‖ ≤ 1) :
    ‖Complex.sinh z - z‖ ≤ ‖z‖^3 := by
  have y := (norm_sub_le _ _).trans (add_le_add (cubic h) (cubic (z:=-z) (by rwa [norm_neg])))
  rw [show Complex.exp z - (1 + z + z^2/2) - (Complex.exp (-z) - (1 + -z + (-z)^2/2)) =
      2 * (Complex.sinh z - z) by rw [Complex.sinh];ring,norm_mul,Complex.norm_ofNat,norm_neg] at y
  linarith only [y]

lemma cosh_error (h : ‖z‖ ≤ 1) :
    ‖Complex.cosh z - 1 - z^2/2‖ ≤ ‖z‖^4 := by
  have y := (norm_add_le _ _).trans (add_le_add (quartic h) (quartic (z:=-z) (by rwa [norm_neg])))
  rw [show Complex.exp z - (1 + z + z^2/2 + z^3/6) +
      (Complex.exp (-z) - (1 + -z + (-z)^2/2 + (-z)^3/6)) =
      2 * (Complex.cosh z - 1 - z^2/2) by rw [Complex.cosh];ring,
    norm_mul,Complex.norm_ofNat,norm_neg] at y
  linarith only [y]

lemma cosh_size (h : ‖z‖ ≤ 1) : ‖Complex.cosh z - 1‖ ≤ ‖z‖^2 := by
  have y := (norm_add_le _ _).trans (add_le_add (Complex.norm_exp_sub_one_sub_id_le h)
    (Complex.norm_exp_sub_one_sub_id_le (x:=-z) (by rwa [norm_neg])))
  rw [show Complex.exp z - 1 - z + (Complex.exp (-z) - 1 - -z) =
      2 * (Complex.cosh z - 1) by rw [Complex.cosh];ring,
    norm_mul,Complex.norm_ofNat,norm_neg] at y
  linarith only [y]

#print axioms sinh_error
#print axioms cosh_error
#print axioms cosh_size

end Pulse
end YMCS.Torus.WilsonLoop.Time
