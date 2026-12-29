import CommonRate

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

open YMCS.AnalyticHistory YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
abbrev Mixed (l : ℕ+) (M : Shape) (J : Type) := A (Key l M J)

def strip (d : ℕ) (F : Mixed l M J) :=
  ∑' n, atom n (if d < deg (high n) then entry n F else 0)

lemma strip_coeff (d : ℕ) (F : Mixed l M J) (n : Key l M J) :
    entry n (strip d F) = if d < deg (high n) then entry n F else 0 := by
  refine sum_entry _ (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    (absolute F).1) _
  split <;> simp

lemma strip_bound (d : ℕ) (W : Weight (Key l M J)) (F : Mixed l M J) :
    cost W (strip d F) ≤ cost W F := by
  apply (SpatialCost.converges W _).tsum_le_tsum _ (SpatialCost.converges W _)
  intro n
  apply mul_le_mul_of_nonneg_left _ (SpatialCost.pos _ _)
  rw [strip_coeff]; split <;> simp

lemma high_zero (z : Slot l M → ℝ) (v : J → ℂ) (n : Key l M J) :
    Occurrence.power (combined (0 : Slot l M → ℝ) v) n =
    (0:ℂ)^deg (high n) * Occurrence.power (combined z v) n := by
  unfold combined
  rw [both_power,both_power,← mul_assoc]
  have y := value_scaled z 0 (high n)
  simpa using congrArg (· * Occurrence.power v (low n)) y

theorem read_strip (z : Slot l M → ℝ) (v : J → ℂ) (hz : ∀ i, |z i| ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) (F : Mixed l M J) :
    evaluate (character (combined z v) (joint_unit hz hv)) (strip 0 F) =
    evaluate (character (combined z v) (joint_unit hz hv)) F -
    evaluate (character (combined 0 v) (joint_unit (by simp) hv)) F := by
  have a := Evaluation.converges (character (combined z v) (joint_unit hz hv)) F
  have b := Evaluation.converges (character (combined (0 : Slot l M → ℝ) v)
    (joint_unit (by simp) hv)) F
  apply (Evaluation.converges (character (combined z v) (joint_unit hz hv)) (strip 0 F)).hasSum.unique
  refine (a.hasSum.sub b.hasSum).congr_fun ?_
  intro n
  change Occurrence.power (combined z v) n * entry n (strip 0 F) =
    Occurrence.power (combined z v) n * entry n F - Occurrence.power (combined 0 v) n * entry n F
  rw [strip_coeff,high_zero z v n]
  split
  · rename_i e
    simp [zero_pow e.ne']
  · rename_i e
    simp [Nat.eq_zero_of_not_pos e]

end
end YMCS.Torus.Vacuum.Slice.TwoFields
