import WSignalFootprint
/-!
# Uniform cubic Taylor remainder for the actual external tag series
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
open Matrix NormedSpace

namespace Rod
open Panel
variable {m n : ℕ} {e : Fin m → Fin n × Color × Color}
  {ι : Type} {s : ι → Piece e} {J : Finset ι}
  {d : ℕ+} {level : ι → ℕ} {debt : ι → ℝ}
  {p : Rule n} {M : ℝ} {F : Series (Fin m)}

open scoped Nat

def quadratic (F : Series (Fin m)) := 1 + F + (1/2:ℝ) • (F^2)

lemma tsum_three {V : Type} [NormedAddCommGroup V]
    {f : ℕ → V} (a : Summable f) :
    ∑' n, f n = f 0 + f 1 + f 2 + ∑' n, f (n+3) := by
  rw [← a.sum_add_tsum_nat_add 3]
  norm_num [sum_range_succ]

lemma cubic (u : ‖F‖ ≤ 1) :
    ‖exp F - quadratic F‖ ≤ ‖F‖^3 := by
  have c := Real.exp_bound' (norm_nonneg _) u (n:=3) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at c
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ] at c
  dsimp only at c
  rw [tsum_three (expSeries_summable' (𝕂:=ℝ) ‖F‖)] at c
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_three (expSeries_summable' (𝕂:=ℝ) F)]
  simp only [quadratic,Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,
    Nat.cast_one,Nat.cast_ofNat,pow_zero,pow_one,inv_one,one_smul,one_div,
    add_sub_cancel_left]
  have g : Function.Injective (fun i : ℕ => i+3) := fun i j e => Nat.add_right_cancel e
  have a := (norm_expSeries_summable' (𝕂:=ℝ) F).comp_injective g
  have b := (expSeries_summable' (𝕂:=ℝ) ‖F‖).comp_injective g
  refine (norm_tsum_le_tsum_norm a).trans ((a.tsum_le_tsum (fun n => Ink.term_bound F (n+3)) b).trans ?_)
  simp only [Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,
    Nat.cast_ofNat,pow_zero,pow_one,inv_one,smul_eq_mul] at c
  simp only [smul_eq_mul]
  linarith only [c,pow_nonneg (norm_nonneg F) 3]

#print axioms quadratic
#print axioms tsum_three
#print axioms cubic
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
