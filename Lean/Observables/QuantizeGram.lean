import SectorEqual

/-!
# Frobenius formulae for the three strip lengths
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

lemma empty_hermitian (T : Gate (model p j h) I) (s : ℕ) :
    (emptyMatrix T s)ᴴ = emptyMatrix T s := by
  unfold emptyMatrix
  rw [← T.reverse_value]
  rfl

lemma empty_twice (T : Gate (model p j h) I) (e : v = t+1+t) :
    emptyMatrix T v = emptyMatrix T t * emptyMatrix T t := by
  unfold emptyMatrix
  rw [← T.join e]
  congr 1
  simp [concat,Mask.both,Mask.mul,Mask.pull,Mask.empty]

lemma hs (A : Mat I) : ‖A‖^2 = (LengthChange.gram A A).re := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [LengthChange.gram,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.re_sum,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,neg_mul,sub_neg_eq_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Real.rpow_two]
  exact (Complex.normSq_eq_norm_sq (A j i)).symm

lemma hs_sub (A B : Mat I) :
    ‖A-B‖^2 = ‖A‖^2 + ‖B‖^2 - 2*(LengthChange.gram A B).re := by
  have h := symmetry A B
  simp only [hs,LengthChange.gram,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re] at *
  linarith

#print axioms empty_hermitian
#print axioms empty_twice
#print axioms hs
#print axioms hs_sub

end YMCS.Marked.Quantize
