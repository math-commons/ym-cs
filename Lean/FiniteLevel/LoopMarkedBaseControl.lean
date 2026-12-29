import LoopMarkedBaseAdvance
/-!
# A spectator pays no global deterministic filler cost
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
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace
variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)
variable (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ)

variable {Y : Finset ι} {s J d level debt} (t : Budget p (Panel.factor d) s J d level debt)
    (base₀ : Initial p s J Y d level)

include t base₀ in
lemma Initial.all (h : Q ⊆ J) :
    ‖process p (Panel.factor d) s Q U‖ ≤
      Real.exp ((∑ j ∈ J, debt j) - ∑ i ∈ Y, debt i) := by
  have g := (base₀.advance p J t le_rfl base₀.small).1
  have w := t.rebate_union (B:=∑ i ∈ Y, debt i) (∅ : Finset (Fin m)) U J le_rfl
  rw [empty_union,rebate_empty] at w
  exact (g Q h U).trans w

include t base₀ in
theorem Initial.control (h : Q ⊆ J) :
    ‖discount s Q * Panel.decode p (Panel.factor d) e 1
      (exp (∑ i ∈ Q, (s i).series) * F)‖ ≤ Real.exp ((∑ i ∈ J, debt i) - ∑ i ∈ Y, debt i) * ‖F‖ := by
  rw [mul_comm (exp _),contact_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  have g := AbsoluteSeries.selection F (univ.image Square.key)
  rw [sum_image Square.key_unique.injOn] at g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro U _
  rw [mul_left_comm,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (base₀.all p U Q t h) (norm_nonneg _)

#print axioms Initial.all
#print axioms Initial.control
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

