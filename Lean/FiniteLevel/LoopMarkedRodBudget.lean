import LoopMarkedRodScalar
/-!
# Incidence and ordered clearing charges for finite activation histories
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

def impact (i : ι) (P : Finset ι) :=
  ∑ j ∈ P with ¬ Disjoint (s j).body (s i).hull, (s j).cost

def toll (j : Fin n) (i : ι) := if j ∈ (s i).hull then 2*(s i).cost else 0

def fee (U : Finset (Fin m)) (i : ι) :=
  debt i + if Disjoint (footprint e U) (s i).hull then 0 else 2*(s i).cost

def cap (P : Finset ι) (U : Finset (Fin m)) :=
  Real.exp ((∑ i ∈ P, fee s debt U i) - U.card * Real.log d.val)

def round (i : ι) := J.filter (fun j => level j ≤ level i)

structure Budget (p : Rule n) (a : ℂ) (s : ι → Piece e)
    (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ) : Prop where
  small : ∀ i ∈ J, ‖(s i).scalar‖ ≤ 1
  incidence : ∀ j : Fin n, (∑ i ∈ J, toll s j i) ≤ Real.log d.val
  paid : ∀ i ∈ J,
    3*‖(s i).scalar‖*(s i).cost + 2*(s i).cost ≤ debt i ∨
    (Balanced p a (s i) ∧
      3*‖(s i).scalar‖*(s i).cost +
        10*(s i).cost * impact s i (round J level i) ≤ debt i)

lemma impact_nn : 0 ≤ impact s i P := sum_nonneg fun j _ => (s j).nn
lemma toll_nn (j : Fin n) : 0 ≤ toll s j i := by
  rw [toll]; split
  · exact mul_nonneg zero_le_two (s i).nn
  exact le_rfl

variable {p a s J d level debt}
lemma Budget.debt_nn (b : Budget p a s J d level debt) (h : i ∈ J) : 0 ≤ debt i := by
  have nn := (s i).nn
  have k := impact_nn s (round J level i) i
  rcases b.paid i h with r|r
  · exact le_trans (by positivity) r
  exact le_trans (by positivity) r.2

lemma Budget.fee_nn (b : Budget p a s J d level debt) (h : i ∈ J) :
    0 ≤ fee s debt U i := by
  refine add_nonneg (b.debt_nn i h) ?_
  have nn := (s i).nn
  split <;> positivity

#print axioms Budget
#print axioms impact_nn
#print axioms toll_nn
#print axioms Budget.debt_nn
#print axioms Budget.fee_nn
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

