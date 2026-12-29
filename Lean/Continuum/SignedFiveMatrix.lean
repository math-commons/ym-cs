import SignedFiveProbability
import CloverShellOpJoint
/-! A local comparison of successive trace lengths. No uniform lower bound on the average phase is needed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

lemma sewn_one (A : Mat I) :
    (∑ x : I × I, ‖A x.1 x.2‖^2) = sewn A 1 := by
  rw [sewn,pow_one,trace,Complex.re_sum,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma trace_sq (A B : Mat I) :
    ‖(A * B).trace‖^2 ≤ sewn A 1 * sewn B 1 := by
  have s : (A*B).trace = ∑ x : I × I, A x.1 x.2 * B x.2 x.1 := by
    simp only [trace,diag_apply,mul_apply,Fintype.sum_prod_type]
  have t : (∑ x : I × I, ‖B x.2 x.1‖^2) = sewn B 1 := by
    rw [← sewn_one,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  have g := sum_mul_sq_le_sq_mul_sq univ (fun x : I × I => ‖A x.1 x.2‖)
    (fun x => ‖B x.2 x.1‖)
  rw [sewn_one,t] at g
  rw [s]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) g
  simpa only [norm_mul] using norm_sum_le univ (fun x : I × I => A x.1 x.2 * B x.2 x.1)

def gapMatrix (T : Mat I) (m D : ℕ) (x y : ℝ) :=
  (x:ℂ) • T^(m+D) - (y:ℂ) • T^m

lemma gap_sewn (T : Mat I) (p : T.PosSemidef) (m D : ℕ) (x y : ℝ) :
    sewn (gapMatrix T m D x y) 1 =
      x^2 * (T^(2*m+2*D)).trace.re - 2*x*y * (T^(2*m+D)).trace.re + y^2 * (T^(2*m)).trace.re := by
  rw [sewn,pow_one,gapMatrix,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,
    conjTranspose_pow,conjTranspose_pow,p.isHermitian.eq,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,← pow_add,trace_sub,trace_smul,
    smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,show m+D+(m+D) = 2*m+2*D by omega,show m+D+m = 2*m+D by omega,
    show m+(m+D) = 2*m+D by omega,show m+m = 2*m by omega]
  ring

end YMCS.Marked.Shell.LocalPhase
end
