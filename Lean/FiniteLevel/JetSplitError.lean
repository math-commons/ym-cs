import JetSplitBill
/-!
# Keeping only terms linear in the odd inputs at each step
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep
open Carry
variable {k : ℤ} (s : PairStep k)

open YMCS.Curvature.Scales Inherited
variable {s} {a : Inherited s}


namespace Split
variable (p : Split a) (v : Terms p)
lemma pair :
    |s.value.im - (v.realPair.densityResponse + v.right.directBase.im +
      v.left.directBase.im)| ≤ p.pairError := by
  have a₁ := no_odd (p.ref.fixed 0) (p.ref.fixed 1)
    (p.ref.real 0) (p.ref.real 1) v.realPair
  have a₂ := one_odd (p.ref.fixed 0) (p.ref.small 1) v.right
  have a₃ := one_odd (p.ref.small 0) (p.ref.fixed 1) v.left
  have a₄ := (Complex.abs_im_le_norm _).trans (s.cross_bill (p.ref.small 0) (p.ref.small 1)).2
  have e := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a₁ a₂)) a₃)) a₄)
  have last : s.cross (p.ref.δ 0) (s.φ 1) 1 =
      s.cross (p.ref.δ 0) (p.ref.g 1) 1 + s.cross (p.ref.δ 0) (p.ref.δ 1) 1 := by
    rw [← p.ref.add 1]
    exact s.cross_add_right 1 (p.ref.fixed 1).valid.1 (p.ref.small 1).valid.1
      (p.ref.small 0).valid.1
  rw [s.pair_at_one,← s.cross_eq,p.ref.identity,last]
  simp only [Complex.add_im]
  refine le_trans (le_of_eq ?_) e
  congr 1
  ring!

theorem error :
    |(a.change + s.value).im - v.total| ≤ p.meanError + p.pairError := by
  rw [Complex.add_im]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (p.mean v) (p.pair v)))
  congr 1
  unfold Terms.total Terms.density Terms.incoming
  ring

#print axioms pair
#print axioms error
end Split
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
