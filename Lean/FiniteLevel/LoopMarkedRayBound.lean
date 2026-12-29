import LoopMarkedUnclip

/-!
# Uniform homogeneous coefficient control on each physical draw
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ray
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
open Slice.BoundMarks (Live)
open YMCS.Degrees YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (ε : ℝ) (x : J → ℂ) (T : TwoFields.Mixed l M J) (X : Modes l M)
variable (hx : disk x) (hu : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)

include hx hu in
lemma piece_bound (d : ℕ) : ‖piece s ε x T d X‖ ≤ ‖T‖ := by
  refine (tsum_of_norm_bounded ((absolute T).1.subtype _).hasSum ?_).trans
    ((Summable.tsum_subtype_le (fun m => ‖entry m T‖) _ (fun _ => norm_nonneg _)
      (absolute T).1).trans (absolute T).2)
  intro a
  split
  · exact Evaluation.bounded (TwoFields.point _ _ hu hx) a.val T
  simp

#print axioms piece_bound
end YMCS.Torus.WilsonLoop.Marked.Ray

