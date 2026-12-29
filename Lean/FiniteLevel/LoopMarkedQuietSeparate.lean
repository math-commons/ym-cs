import LoopMarkedQuietTicket
/-!
# Separate balanced clearances from individually traceless couplings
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
theorem Budget.separate (b : 0 ≤ M) (ok : ι → Prop)
    (u : ∀ i ∈ J, ¬ ok i → Quiet p (Panel.factor d) (s i) ∧ (s i).body.card ≤ 2) :
    ‖process p (Panel.factor d) s J ∅ - p.fn 1‖ ≤
      ((∑ i ∈ J, if ok i then debt i else 0) +
        (∑ i ∈ J, if ok i then 0 else (s i).cost) * ((∑ j ∈ J, debt j) + 2*M)) *
        Real.exp (∑ j ∈ J, debt j) := by
  let cut (i : ι) := (if ok i then debt i else 0) +
    (if ok i then 0 else (s i).cost)*((∑ j ∈ J, debt j) + 2*M)
  have z : (∑ i ∈ J, cut i) = (∑ i ∈ J, if ok i then debt i else 0) +
        (∑ i ∈ J, if ok i then 0 else (s i).cost) * ((∑ j ∈ J, debt j) + 2*M) := by
    rw [sum_mul,← sum_add_distrib]
  rw [← z,← clear_base p (Panel.factor d) (s:=s)]
  apply chronological J (fun Q => process p (Panel.factor d) s Q ∅) cut _ level J le_rfl
  intro i hi Q q z
  by_cases y : ok i
  · have a := t.fixed_ticket p ∅ Q i hi q z
    simpa [cut,y,fee,footprint] using a
  have a := u i hi y
  simpa [cut,y] using t.isolated p Q i limit b (q.trans (filter_subset _ J)) z a.1 a.2

#print axioms Budget.separate
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

