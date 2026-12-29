import TraceDeterminant
import TraceRows
import Evaluation

open Matrix Finset Filter
open scoped Classical
noncomputable section
namespace YMCS.TraceSeries
open KernelRows SpatialCost AbsoluteSeries
variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M]
    {g : Geometry I M} {X Y : Matrix I I (A M)} {q e : ℝ}
open Evaluation
open scoped NNReal Matrix.Norms.Operator

lemma eval_bound (v : Value M) (h : Rows g X q) (lo : 0 ≤ q) :
    ‖X.map (evaluate v)‖ ≤ q := by
  let a : ℝ≥0 := ⟨q,lo⟩
  change (↑‖X.map (evaluate v)‖₊ : ℝ) ≤ ↑a
  rw [Matrix.linfty_opNNNorm_def,NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe,NNReal.coe_sum]
  refine le_trans (sum_le_sum fun j _ => ?_) (h i)
  exact (contract v _).trans (boundNorm _ _)

omit [DecidableEq I] in
lemma trace_read (v : Value M) (Z : Matrix I I (A M)) :
    evaluate v Z.trace = (Z.map (evaluate v)).trace := by
  simp [trace]

lemma read_limit (v : Value M) (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    evaluate v (logs X).trace = ∑' n : ℕ, coeff n • ((X.map (evaluate v))^(n+1)).trace := by
  have a := (sum_log h lo hi).1
  have b : Continuous (traceAddMonoidHom I (A M)) := continuous_id.matrix_trace
  have d := (Evaluation.test v).hasSum (a.map (traceAddMonoidHom I (A M)) b)
  change HasSum (fun n : ℕ => evaluate v (Matrix.trace (coeff n • X^(n+1))))
    (evaluate v (logs X).trace) at d
  have pw (n : ℕ) : (X^n).map (evaluate v) = X.map (evaluate v)^n :=
    map_pow (evaluate v).mapMatrix X n
  simp only [trace_smul,map_smul,trace_read,pw] at d
  rw [trace_read]
  exact d.tsum_eq.symm

theorem log_det [Nonempty I] (v : Value M) (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    Complex.exp (-evaluate v (logs X).trace) = (1 - X.map (evaluate v)).det := by
  rw [read_limit v h lo hi]
  exact log_series _ ((eval_bound v h lo).trans hi)

end YMCS.TraceSeries
end
