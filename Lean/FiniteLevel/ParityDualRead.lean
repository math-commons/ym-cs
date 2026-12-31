import ParityDualLimit
/-!
# Recovering the joint series and its linear high part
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

def onlyOne (d : ℕ) := d = 1

theorem dual_value (h : noFirst T) (t : ℝ) :
    BoundMarks.value s ε (t • X) (atLow (t • u)) T =
      (t:ℂ)^2 * dualSum s ε u T X (fun _ => True) t := by
  rw [dualSum,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change coefficient s ε (atLow (t • u)) T (t • X) a = _
  rw [joint_row,dualTerm,if_pos trivial,← mul_assoc,← pow_add]
  rcases lt_or_ge (totalOrder a) 2 with b | b
  · rw [below_two s ε u T X h b,mul_zero,mul_zero]
  rw [Nat.add_sub_of_le b]

theorem dual_piece (h : noFirst T) (t : ℝ) :
    piece s ε (atLow (t • u)) T 1 X =
      (t:ℂ) * dualSum s ε u T X onlyOne t := by
  rw [dualSum,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change (if order a = 1 then coefficient s ε (atLow (t • u)) T X a else 0) = _
  by_cases e : order a = 1
  · rw [dualTerm,if_pos (show onlyOne (order a) from e),if_pos e]
    rw [scaled_row,← mul_assoc,← pow_succ']
    rcases lt_or_ge (totalOrder a) 2 with b | b
    · rw [below_two s ε u T X h b,mul_zero,mul_zero]
    rw [show totalOrder a - 2 + 1 = lowOrder a by unfold totalOrder at *; omega]
  rw [dualTerm,if_neg (show ¬ onlyOne (order a) from e),if_neg e,mul_zero]

#print axioms dual_value
#print axioms dual_piece
end YMCS.Torus.WilsonLoop.Marked.Ray
end
