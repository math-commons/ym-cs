import LoopTimeChargeSmooth
/-!
# Finite scalar features tensored with the fermionic row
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

def slice (u : I → ℂ) (A : Mat J) : Matrix (I × J) J ℂ :=
  Matrix.of (fun i j => u i.1 * A i.2 j)

def repeatMat (I : Type) [DecidableEq I] (A : Mat J) : Mat (I × J) :=
  Matrix.of (fun i j => if i.1 = j.1 then A i.2 j.2 else 0)

omit [Fintype I] [Fintype J] in
lemma slice_cont {X : Type} [TopologicalSpace X] {u : I → X → ℂ} {A : X → Mat J}
    (a : ∀ i, Continuous (u i)) (b : Continuous A) :
    Continuous (fun x => slice (fun i => u i x) (A x)) :=
  continuous_matrix fun _ _ => (a _).mul (b.matrix_elem _ _)

lemma adj_slice (u v : I → ℂ) (A B : Mat J) :
    (slice u A)ᴴ * slice v B = (∑ i, conj (u i) * v i) • (Aᴴ * B) := by
  ext i j
  simp only [Matrix.mul_apply,slice,conjTranspose_apply,of_apply,Complex.star_def,
    map_mul,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  ring

lemma repeat_slice [DecidableEq I] (u : I → ℂ) (A B : Mat J) :
    repeatMat I A * slice u B = slice u (A * B) := by
  ext i j
  simp [repeatMat,slice,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

end Charge

#print axioms Charge.slice_cont
#print axioms Charge.adj_slice
#print axioms Charge.repeat_slice

end YMCS.Torus.WilsonLoop.Time
