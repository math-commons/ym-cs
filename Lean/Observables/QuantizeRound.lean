import QuantizeGram

/-!
# Rounding a Hermitian almost projection uniformly in its matrix size
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

def mark (x : ℝ) : ℕ := if 1/2 ≤ x then 1 else 0

lemma rounded (x : ℝ) : |(mark x:ℝ) - x^2| ≤ 6 * (|x| * |x*x-x|) := by
  rw [show x*x-x = x*(x-1) by ring,abs_mul,← mul_assoc (|x|),← sq,sq_abs]
  unfold mark
  split
  next h =>
    rw [Nat.cast_one,show 1-x^2 = -(x-1)*(x+1) by ring,abs_mul,abs_neg,
      abs_of_pos (show 0 < x+1 by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right (show x+1 ≤ 6*x^2 by nlinarith)
      (abs_nonneg (x-1))]
  next h =>
    rw [Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg x),
      abs_of_neg (by linarith : x-1 < 0)]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 6 * -(x-1) by linarith) (sq_nonneg x)]

lemma rounded_sum (f : I → ℝ) :
    ∃ k : ℕ, |(k:ℝ) - ∑ i, f i ^ 2| ≤
      6 * (Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ i, (f i*f i-f i)^2)) := by
  refine ⟨∑ i,mark (f i),?_⟩
  rw [Nat.cast_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum fun i _ => rounded (f i)).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  simpa only [sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |f i|) (fun i => |f i*f i-f i|)

lemma norm_diagonal (u : unitary (Mat I)) (f : I → ℝ) :
    ‖Unitary.conjStarAlgAut ℂ (Mat I) u (Matrix.diagonal (fun i => (f i:ℂ)))‖^2 =
      ∑ i, (f i)^2 := by
  rw [hs,LengthChange.gram,← Matrix.star_eq_conjTranspose,← map_star,← map_mul,
    Unitary.conjStarAlgAut_apply,trace_mul_cycle,u.property.1,one_mul,
    Matrix.star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,trace_diagonal]
  simp [Complex.re_sum,sq]

#print axioms rounded
#print axioms rounded_sum
#print axioms norm_diagonal

end YMCS.Marked.Quantize
