import WatchForms
import ForceMoments
/-!
# Even parts of bounded-frequency diagonal insertions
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {L : Type} {m n : ℕ} {K D : ℝ}
variable {F : (Fin (n+1) → L) → ℝ → ℂ} {g : ℂ → ℂ}

def rest (z : ℂ) := (Complex.exp z - 1 + (Complex.exp (-z) - 1))/2

lemma rest_bound {z : ℂ} (v : ‖z‖ ≤ 1) : ‖rest z‖ ≤ ‖z‖^2 := by
  have h := (norm_add_le _ _).trans (add_le_add (Complex.norm_exp_sub_one_sub_id_le v)
    (Complex.norm_exp_sub_one_sub_id_le (x:=-z) (by rwa [norm_neg])))
  rw [norm_neg,show Complex.exp z - 1 - z + (Complex.exp (-z) - 1 - -z) =
      2 * rest z by unfold rest;ring,norm_mul,Complex.norm_ofNat] at h
  linarith only [h]

variable [DecidableEq I]

def eval (T : Mat I) (q : I → ℝ) (z : ℂ) := trace (T * Charge.energy q z)

lemma eval_sum (T : Mat I) (q : I → ℝ) (z : ℂ) :
    eval T q z = ∑ i, T i i * Complex.exp (q i*z) := by
  simp only [eval,Charge.energy,trace,diag_apply,Matrix.mul_diagonal]

lemma total (T : Mat I) (q : I → ℝ) : Differentiable ℂ (eval T q) := by
  simp_rw [show eval T q = (fun z => ∑ i,T i i * Complex.exp (q i*z)) from
    funext (eval_sum T q)]
  fun_prop

lemma trace_rest (T : Mat I) (q : I → ℝ) (z : ℂ) (u : eval T q (-z) = eval T q z) :
    eval T q z - eval T q 0 = trace (T * Matrix.diagonal (fun i => rest (q i*z))) := by
  rw [show eval T q z - eval T q 0 =
    (eval T q z - eval T q 0 + (eval T q (-z) - eval T q 0))/2 by rw [u];ring]
  simp only [eval_sum,← sum_sub_distrib,← sum_add_distrib,sum_div,
    trace,diag_apply,Matrix.mul_diagonal,mul_neg,mul_zero,Complex.exp_zero,rest]
  refine sum_congr rfl fun i _ => ?_
  ring

#print axioms rest_bound
#print axioms total
#print axioms trace_rest

end Watch
end YMCS.Torus.WilsonLoop.Time
