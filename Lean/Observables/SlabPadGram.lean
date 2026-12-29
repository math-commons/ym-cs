import FixedTorusTests

/-!
# Appending an empty Wilson slab costs its squared Hilbert–Schmidt norm
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open scoped Matrix.Norms.Frobenius

lemma gram_sq (A : Mat I) : (gram A A).re = ‖A‖^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [LengthChange.gram,Matrix.trace,diag_apply,mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.conj_mul',Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re]
  simp only [Real.rpow_two]
  rw [sum_comm]

lemma gram_pad (A D : Mat I) :
    (gram (D*A) (D*A)).re ≤ (gram A A).re * (gram D D).re := by
  rw [gram_sq,gram_sq,gram_sq,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le D A) _

lemma pad_matrix (T : Gate (model p j h) I) (e : t = r+1+s)
    (f : S → Mask (Interior N r)) (z : S → ℂ) :
    testMatrix T (fun i => concat e (f i) Mask.empty) z =
      emptyMatrix T s * testMatrix T f z := by
  simp only [testMatrix,emptyMatrix,Matrix.mul_sum,mul_smul_comm,T.join]

lemma pad_read (e : t = r+1+s) (f : S → Mask (Interior N r)) (z : S → ℂ) :
    mixture (fun i => concat e (f i) Mask.empty) z = mixture f z ∘ left e := by
  funext x
  simp [mixture,concat,Mask.pull,Mask.both,Mask.mul,Mask.empty]

#print axioms gram_sq
#print axioms gram_pad
#print axioms pad_matrix
#print axioms pad_read

end YMCS.Marked.Padding
