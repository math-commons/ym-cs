import BeamTable
/-!
# A chord estimate for the part of the circle that grows toward its last date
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


variable {x : ℝ} {n j : ℕ}

lemma slopes (a : 0 ≤ x) (b : x ≤ 1) (m : ℕ) :
    m * (1-x) * x^m ≤ 1-x^m ∧ 1-x^m ≤ m * (1-x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have v := pow_le_one₀ a b (n:=m)
    have k := sub_nonneg.mpr b
    have w := mul_le_of_le_one_right (pow_nonneg a m) b
    rw [pow_succ,Nat.cast_succ]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left w (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) k)]
    · nlinarith

lemma chord (a : 0 ≤ x) (b : x ≤ 1) (h : j ≤ n) :
    n * (x^(n-j) - x^n) ≤ j * (1 - x^n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,pow_add,Nat.cast_add]
  have r := mul_le_mul_of_nonneg_right (slopes a b j).2
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (pow_nonneg a m))
  have t := mul_le_mul_of_nonneg_left (slopes a b m).1 (Nat.cast_nonneg (α:=ℝ) j)
  nlinarith only [r,t]

#print axioms slopes
#print axioms chord

end Beam
end YMCS.Torus.WilsonLoop.Time
