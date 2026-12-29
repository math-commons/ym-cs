import BeamClip
/-!
# One nonnegative moment sequence below the entire thermal array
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


variable {n : ℕ} (D : Table n) {j : ℕ}

def Table.rate (i : D.label) := clip (D.left i) (D.right i)
def Table.weight (i : D.label) := D.c i * D.v i ^ n

lemma Table.weight_pos (i : D.label) : 0 ≤ D.weight i :=
  mul_nonneg (D.pos _) (pow_nonneg (D.right _) _)

def Table.trim (j : ℕ) := ∑ i, D.weight i * (D.rate i).val ^ j

theorem Table.shortfall (h : j ≤ n) :
    0 ≤ D.sum j - D.trim j ∧ n * (D.sum j - D.trim j) ≤ j * D.sum n := by
  have t i := clip_error (D.left i) (D.right i) h
  have w : D.sum j - D.trim j =
      ∑ i, D.c i * (D.u i^j * D.v i^(n-j) - D.v i^n * (D.rate i).val ^ j) := by
    simp only [Table.sum,trim,weight,mul_sub,← mul_assoc,sum_sub_distrib]
  rw [w]
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (D.pos _) (t i).1),?_⟩
  rw [Table.sum,mul_sum,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [Nat.sub_self,pow_zero,mul_one,mul_left_comm,mul_left_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left (t i).2 (D.pos _)

lemma Table.mass : ∑ i, D.weight i = D.sum 0 := by
  simp [weight,Table.sum]

#print axioms Table.shortfall
#print axioms Table.mass

end Beam
end YMCS.Torus.WilsonLoop.Time
