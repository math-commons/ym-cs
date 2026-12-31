import ParityDualRead
/-!
# Only the mixed term changes when the retained background is turned on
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
    (s : Scale l m H) (ε : ℝ) (u : J → ℝ) (T : TwoFields.Mixed l M J) (X : Modes l M)

lemma disk_origin : disk (atLow (0 : J → ℝ)) := by intro j; simp [atLow]

lemma dual_atom (h : noFirst T) (a : Live l M J) :
    dualTerm s ε u T X (fun _ => True) 0 a - dualTerm s ε 0 T X (fun _ => True) 0 a =
      dualTerm s ε u T X onlyOne 0 a := by
  have low := scaled_row s ε u T X 0 a
  rw [zero_smul,Complex.ofReal_zero] at low
  have live : 1 ≤ order a := a.property
  simp only [dualTerm,if_true,onlyOne,Complex.ofReal_zero,low]
  by_cases b : lowOrder a = 0
  · rw [b,pow_zero,one_mul,sub_self]
    split
    next e =>
      rw [below_two s ε u T X h (by unfold totalOrder; omega),mul_zero]
    rfl
  rw [zero_pow b,zero_mul,mul_zero,sub_zero]
  split
  · rfl
  next e =>
    rw [zero_pow (show totalOrder a - 2 ≠ 0 by unfold totalOrder; omega),zero_mul]


variable (hu : disk (atLow u)) (hx : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)
include hu hx in
theorem dual_split (h : noFirst T) :
    dualSum s ε u T X (fun _ => True) 0 - dualSum s ε 0 T X (fun _ => True) 0 =
      dualSum s ε u T X onlyOne 0 := by
  have k (w : J → ℝ) (d : disk (atLow w)) :
      Summable (dualTerm s ε w T X (fun _ => True) 0) :=
    Summable.of_norm_bounded ((absolute T).1.subtype _)
      (dual_bound s ε w T X d hx _ (by simp))
  unfold dualSum
  rw [← (k u hu).tsum_sub (k 0 disk_origin)]
  exact tsum_congr (dual_atom s ε u T X h)

#print axioms dual_split
end YMCS.Torus.WilsonLoop.Marked.Ray
end
