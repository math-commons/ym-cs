import LoopMarkedQuietAct
/-!
# A first cross term on disjoint traces must interact again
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

variable {s J d level debt} (t : Budget p (Panel.factor d) s J d level debt)
variable {M : ℝ} (limit : ∀ j, (∑ k ∈ J, toll s j k) ≤ M)

include t limit in
theorem Budget.isolated (b : 0 ≤ M) (q : Q ⊆ J) (z : i ∉ Q)
    (u : Quiet p (Panel.factor d) (s i)) (small : (s i).body.card ≤ 2) :
    ‖process p (Panel.factor d) s (insert i Q) ∅ - process p (Panel.factor d) s Q ∅‖ ≤
      ((s i).cost * ((∑ j ∈ J, debt j) + 2*M)) * Real.exp (∑ j ∈ J, debt j) := by
  rw [step _ _ _ _ _ _ z,u.1,neg_zero,Complex.exp_zero,one_mul,add_sub_cancel_left,mul_assoc]
  have h : act (s i).series (process p (Panel.factor d) s ∅) ∅ = 0 :=
    (on_base p _ (s i).series (s:=s)).trans u.2
  have n : 0 ≤ (∑ j ∈ J, debt j) := sum_nonneg (fun j k => t.debt_nn j k)
  rw [← sub_zero (act _ _ _),← h,← act_sub]
  apply act_on_body (s i) _ (by positivity)
  intro V v
  rw [Pi.sub_apply]
  have a := t.excursion p V Q limit q
  rw [v] at a
  exact a.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast small) b))
    (Real.exp_pos _).le)

#print axioms Budget.isolated
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

