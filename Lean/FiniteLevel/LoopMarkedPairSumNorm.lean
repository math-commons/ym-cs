import LoopMarkedPairSumBodies
/-!
# Entry-wise tensor prices with explicit absolute constants
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable

open scoped Matrix.Norms.L2Operator
open Matrix
namespace PairSum
open Ink (slot)
open Rod (Piece lives footprint)
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (e : Fin m → Fin n × Color × Color) (i j : Fin n)
    (A : Fin n → Fin n → ℝ) (D : Fin n → Block) (X Y : Block)
    (r t : Fin m) (z : ℂ)
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)

lemma generator_unit (a : Axis) : ‖generator a‖ = 1 := Ink.unit_norm (halfturn a)

lemma pair_bound (a b c d : Color) : ‖casimir a b c d‖ ≤ 3 := by
  refine (norm_sum_le _ _).trans ?_
  have h (k : Axis) (i j : Color) : ‖generator k i j‖ ≤ 1 :=
    (Ink.at_most _ _ _).trans (generator_unit _).le
  refine le_trans (sum_le_sum (s:=univ) (fun k : Axis => fun _ => (show ‖generator k a b * generator k c d‖ ≤ (1:ℝ) from ?_))) ?_
  · rw [norm_mul]
    exact mul_le_one₀ (h _ _ _) (norm_nonneg _) (h _ _ _)
  simp [Axis]

def copies (d : ℕ+) := 4 * (d.val:ℝ)

lemma single_norm : ‖single (Panel.labels g) i X‖ ≤ copies d * ‖X‖ := by
  unfold single
  refine (norm_sum_le _ _).trans ?_
  have a := sum_le_sum (s:=fibre (Panel.labels g) i)
    (fun r _ => Ink.at_most X (Ink.left (Panel.labels g) r) (Ink.right (Panel.labels g) r))
  simp only [Square.letter,norm_atom]
  simpa [card,copies] using a

lemma cross_norm (y : ℝ) :
    ‖cross (Panel.labels g) i j y‖ ≤ copies d * (copies d * (|y| * 3/2)) := by
  unfold cross
  refine (norm_sum_le _ _).trans ?_
  have c (i : Fin n) (z : ℝ) :
      (∑ _ ∈ fibre (Panel.labels g) i, z) = copies d * z := by simp [card,copies]
  rw [← c i]
  apply sum_le_sum
  intro _ _
  rw [← c j]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro _ _
  rw [pairLetter,norm_atom,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_ofNat]
  gcongr
  exact pair_bound _ _ _ _

#print axioms generator_unit
#print axioms pair_bound
#print axioms single_norm
#print axioms cross_norm
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

