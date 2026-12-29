import MixedTuning
/-!
# Discount the anchors with zero surplus
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

namespace Coarse

def weightAt (P : Parameters) (i : RootIndex l M) :=
  if surplus i = 0 then Mixed.light P else (1:ℝ)

def discounted (P : Parameters) : Source l M J := fun i => weightAt P i • G i

theorem agrees (a : Letter l M J) (P : Parameters) :
    weightAt P a.val.1 =
    Mixed.discount (Mixed.light P) ((weighted s q G).p a) ((weighted s q G).d a) := by
  have w := (relations (dropLow a)).1
  change deg (high a.val.2) = powerAt (dropLow a) + surplus a.val.1 at w
  change weightAt P a.val.1 = Mixed.discount _ (powerAt (dropLow a)) (deg (high a.val.2))
  unfold weightAt Mixed.discount
  split_ifs <;> first | rfl | omega

lemma charged (a : Letter l M J) (P : Parameters) :
    (weighted s q (discounted G P)).charge P a = Mixed.fee (weighted s q G) P a := by
  rw [Mixed.fee,← agrees]
  have h : 0 ≤ weightAt P a.val.1 := by
    unfold weightAt
    split
    · exact (Mixed.light_pos P).le
    exact zero_le_one
  simp only [Input.charge,weighted,input,coeffAt,discounted,YMCS.AbsoluteSeries.scale,
    norm_mul,norm_smul,Real.norm_eq_abs, abs_of_nonneg h]
  ring

theorem mixed_row [LinearOrder (Free l M)]
    (b : Anchors s q C (discounted G P)) (a : Ready s C P) :
    Mixed.Row (weighted s q G) P := by
  intro F i
  simp_rw [← charged]
  exact RootCount.row (budget s q _ b a) F i

#print axioms charged
#print axioms mixed_row

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
