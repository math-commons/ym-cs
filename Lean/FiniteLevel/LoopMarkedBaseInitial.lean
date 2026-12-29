import LoopMarkedBaseStep
/-!
# Level-zero subsets which already realize a contractive matrix background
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

variable (Y : Finset ι)

structure Initial (p : Rule n) (s : ι → Piece e) (J Y : Finset ι)
    (d : ℕ+) (level : ι → ℕ) : Prop where
  small : Y ⊆ J
  zero : ∀ i ∈ Y, level i = 0
  only : ∀ i ∈ J, level i = 0 → i ∈ Y
  controls : ∀ Q ⊆ Y, ∀ U, ‖process p (Panel.factor d) s Q U‖ ≤ ‖Panel.factor d‖ ^ U.card

lemma rebate_empty (B : ℝ) :
    rebated s d debt B P ∅ = Real.exp ((∑ j ∈ P, debt j)-B) := by
  rw [rebated,clear_cap,← Real.exp_add,sub_eq_add_neg]

lemma rebate_start :
    ‖Panel.factor d‖^U.card ≤ rebated s d debt (∑ i ∈ Y, debt i) Y U := by
  rw [← cap_origin U s d debt,cap,rebated,cap,← Real.exp_add,
    Real.exp_le_exp,sum_empty]
  have w := sum_le_sum (s:=Y) (f:=debt) (g:=fee s debt U) (by
    intro j _
    apply le_add_of_nonneg_right
    have x := (s j).nn
    split <;> positivity)
  linarith only [w]

variable {s J Y d level debt} (t : Budget p (Panel.factor d) s J d level debt)
    (base₀ : Initial p s J Y d level)

include base₀ in
lemma Initial.advanced :
    Advanced p (Panel.factor d) s d debt (∑ i ∈ Y, debt i) Y :=
  fun Q h U => (base₀.controls Q h U).trans
    (rebate_start _ _ _ _ _)

#print axioms Initial
#print axioms rebate_empty
#print axioms rebate_start
#print axioms Initial.advanced
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

