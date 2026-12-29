import LoopMarkedSelection
/-!
# Matrix contractions for an open Wilson slot and normalized closure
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
namespace Ink
variable {m n : ℕ}

lemma unit_norm (U : SU) : ‖U.val‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  exact U.property.1

lemma basis_norm (i j : Color) : ‖Matrix.single i j (1:ℂ)‖ ≤ 1 := by
  have e : ‖Matrix.single i j (1:ℂ)‖ * ‖Matrix.single i j (1:ℂ)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,star_eq_conjTranspose,conjTranspose_single,
      star_one,single_mul_single_same,← diagonal_single,l2_opNorm_diagonal]
    simp
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro a
    by_cases t : a = j <;> simp [t]
  nlinarith

lemma at_most (D : Block) (i j : Color) : ‖D i j‖ ≤ ‖D‖ := by
  let v := EuclideanSpace.single j (1:ℂ)
  have e : ‖v‖ = 1 := by simp [v]
  have h := l2_opNorm_mulVec D v
  rw [e,mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  simp [v]

lemma product (D : Fin n → Block) (b : ∀ i, ‖D i‖ ≤ 1) :
    ‖(List.ofFn D).prod‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (b _) (norm_nonneg _) (ih _ (fun i => b _)))

lemma bound (D : Fin n → Block) (b : ∀ i, ‖D i‖ ≤ 1) :
    ‖(List.ofFn D).prod.trace / 2‖ ≤ 1 := by
  rw [norm_div,trace_fin_two,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (norm_add_le _ _).trans ((add_le_add ((at_most _ _ _).trans (product D b))
    ((at_most _ _ _).trans (product D b))).trans (by norm_num))

#print axioms unit_norm
#print axioms basis_norm
#print axioms at_most
#print axioms product
#print axioms bound
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
