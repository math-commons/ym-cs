import ParityDiracTrace
/-!
# Translation and inversion of the single-propagator trace

Use the twists of the physical seam under translation. Under
inversion the order of multiplication reverses, so apply trace
cyclicity once before taking the adjoint.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate Matrix.Norms.Elementwise
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}
open Matrix YMCS.Marked.Reversal

def single (U : Field N) := (((free N)⁻¹ * Torus.dirac U).trace)

lemma reindex_trace (e : State N ≃ State N) (X : Operator N) :
    (X.submatrix e e).trace = X.trace :=
  Equiv.sum_comp e (fun i => X i i)

lemma solve {X Y : Operator N} (h : free N * X = Y) :
    (free N)⁻¹ * Y = X := by
  rw [← h,← mul_assoc,Matrix.nonsing_inv_mul _ (free_unit N),one_mul]

lemma conjugate_twice (v : Site N) : Rigid.twists v * Rigid.twists v = 1 := by
  rw [Rigid.twists,diagonal_mul_diagonal]
  have z : (fun x : State N => Rigid.phase v x.1 * Rigid.phase v x.1) = fun _ => (1:ℂ) :=
    funext fun _ => Rigid.phase_sq _ _
  rw [z,diagonal_one]

def shiftMatrix (v : Site N) (X : Operator N) :=
  Rigid.twists v * X.submatrix (Rigid.lift v) (Rigid.lift v) * Rigid.twists v

lemma shift_product (v : Site N) (X Y : Operator N) :
    shiftMatrix v X * shiftMatrix v Y = shiftMatrix v (X * Y) := by
  unfold shiftMatrix
  rw [mul_assoc (_ * _),← mul_assoc (Rigid.twists v) (_ * _),
    ← mul_assoc (Rigid.twists v) (Rigid.twists v),conjugate_twice,one_mul,
    ← mul_assoc,mul_assoc (Rigid.twists v),submatrix_mul_equiv]

lemma shift_trace (v : Site N) (X : Operator N) : (shiftMatrix v X).trace = X.trace := by
  rw [shiftMatrix,trace_mul_comm,← mul_assoc,conjugate_twice,one_mul,reindex_trace]

theorem single_slide (v : Site N) (U : Field N) :
    single (Rigid.slide v U) = single U := by
  have f : free N = shiftMatrix v (free N) := Rigid.dirac_turn v 1
  have e : free N * shiftMatrix v ((free N)⁻¹ * Torus.dirac U) = Torus.dirac (Rigid.slide v U) := by
    conv_lhs => lhs; rw [f]
    rw [shift_product,← mul_assoc,Matrix.mul_nonsing_inv _ (free_unit N),one_mul]
    exact (Rigid.dirac_turn v U).symm
  rw [single,solve e,shift_trace]
  rfl

def reverseMatrix (X : Operator N) := Xᴴ.submatrix stateRev stateRev

lemma reverse_product (X Y : Operator N) :
    reverseMatrix X * reverseMatrix Y = reverseMatrix (Y * X) := by
  rw [reverseMatrix,reverseMatrix,reverseMatrix,submatrix_mul_equiv,conjTranspose_mul]

theorem single_invert (U : Field N) : single (pull U) = conj (single U) := by
  have f : free N = reverseMatrix (free N) := by
    have z : pull (1:Field N) = 1 := by funext; simp [pull,rearrange]
    exact (congrArg Torus.dirac z.symm).trans (dirac_rev _)
  have e : free N * reverseMatrix (Torus.dirac U * (free N)⁻¹) = Torus.dirac (pull U) := by
    conv_lhs => lhs; rw [f]
    rw [reverse_product,mul_assoc,Matrix.nonsing_inv_mul _ (free_unit N),mul_one]
    exact (dirac_rev U).symm
  rw [single,solve e,reverseMatrix,reindex_trace,trace_conjTranspose,trace_mul_comm,single,Complex.star_def]

#print axioms single_slide
#print axioms single_invert
end YMCS.Curvature.Block.Wilson
end
