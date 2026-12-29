import RootCongruence

open Matrix Finset Filter Topology
open scoped Classical
namespace YMCS.Jacobian
noncomputable section
open AbsoluteSeries SpatialCost KernelRows
variable {I M : Type} [Fintype I] [AddCommMonoid M]
  {g : Geometry I M} {X Y Z : Matrix I I (A M)} {q e : ℝ}

open Evaluation
variable [DecidableEq I]

structure Response (g : Geometry I M) (X : Matrix I I (A M)) (q : ℝ) : Prop where
  matrix : Rows g X q
  root : Correction g X q
  inverse : ∃ R, R*(1-X) = 1 ∧ (1-X)*R = 1 ∧ Rows g R 2
  log : Rows g (TraceSeries.logs X) (2*q)
  determinant : ∀ v : Value M, Complex.exp (-evaluate v (TraceSeries.logs X).trace) =
    (1 - read v X).det

theorem response (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    Response g X q := by
  refine ⟨h,correction h lo hi,TraceSeries.resolvent_rows h lo hi,
    (TraceSeries.sum_log h lo hi).2,?_⟩
  intro v
  cases isEmpty_or_nonempty I with
  | inl a => simp [Matrix.trace,Matrix.det_isEmpty]
  | inr a => exact TraceSeries.log_det v h lo hi

end
end YMCS.Jacobian
