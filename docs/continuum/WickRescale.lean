import WickLaws
/-!
# The three inverse scale factors in each closed moment
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}

open YMCS.Curvature.Block
open PairStep PairStep.Inherited Transport
open ProbabilityTheory
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)


section
variable {ι : Type} [Fintype ι] (K X Y U D V : Moments.Mat ι) (c : ℝ)

theorem pair_cross (a b : ℝ) :
    Gaussian.pair (a • X) (b • Y) D = (a*b) • Gaussian.pair X Y D := by
  simp only [Gaussian.pair,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem pair_rescale :
    Gaussian.pair X Y (c • U) = c • Gaussian.pair X Y U := by
  simp only [Gaussian.pair,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem tree_rescale :
    tree K X Y (c • U) = c^2 • tree K X Y U := by
  simp only [Gaussian.tree,Gaussian.arm,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem raw_rescale :
    rawMoment K X Y (c • U) (c • D) = c^3 * rawMoment K X Y U D := by
  simp only [rawMoment,tri,tree_rescale,pair_rescale,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul]
  ring

theorem old_rescale :
    oldMoment K X Y (c • U) (c • D) = c^3 * oldMoment K X Y U D := by
  simp only [oldMoment,tree_rescale,pair_rescale,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul]
  ring

theorem added_rescale :
    addedMoment K X Y (c • U) (c • D) (c • V) = c^3 * addedMoment K X Y U D V := by
  simp only [addedMoment,Gaussian.pair,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  ring

end
theorem past_eq (i : ℕ) :
    A.past t ht q i = (t.frame 0).scale⁻¹ • YMCS.CloverTail.Wick.prior (A.curls t ht q) i := by
  simp only [past,piece,YMCS.CloverTail.Wick.prior,Finset.smul_sum]

theorem rescale (hg : 0 < g) (a : ℝ) :
    A.physicalScale t * ((t.frame 0).scale⁻¹^3 * a) = factor g l w * a := by
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv,A.conversion t hg]

#print axioms raw_rescale
#print axioms old_rescale
#print axioms added_rescale
#print axioms rescale

end Aligned
end YMCS.Torus.ParityClover.Grid
end
