import WSignalCollect
import WSignalGeometry
/-!
# Exact ordered second coefficient after the physical counterterm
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

namespace PairSum
variable {m n o h : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*(n+o)) × Fin d.val)
    (R : Fin h → MatrixAt (n+o))
    (w : ∀ i j : Fin (n+o), Choice (twins n o) i j) (ok : Within (n:=n) (o:=o) w)

variable (A : Fin n → Fin o → ℝ)

def fresh (i : Fin n) (j : Fin o) :=
  ∑ k, ∑ r, if i ≠ k ∧ j ≠ r then A k r else 0

def ordered := ∑ i, ∑ j, A i j * fresh A i j

theorem half_pair :
    Panel.decode (twins n o) (Panel.factor d) (Panel.labels g) 1 ((halfSeries g A)^2) =
      ((3/4*ordered A:ℝ) : ℂ) := by
  rw [pow_two,halfSeries,ordered]
  simp only [sum_mul,mul_sum,map_sum,cross_twice,fresh,mul_ite,mul_zero]
  push_cast
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro r _
  simp only [show i ≠ k ↔ k ≠ i from ne_comm,show j ≠ r ↔ r ≠ j from ne_comm]
  split <;> push_cast <;> ring

include ok in
theorem ordered_exchange (s : ∀ u, symmetric (R u)) :
    exchangeSecond g (twins n o) R w = ((3/2*ordered (mixed (n:=n) (o:=o) R) : ℝ) : ℂ) := by
  rw [exchangeSecond,together g _ R w ok s,show ∀ x : Series (Fin m),
    (x+x)^2 = x^2+x^2+(x^2+x^2) by intro x;ring,map_add,map_add,half_pair,Complex.real_smul]
  push_cast
  ring

#print axioms ordered
#print axioms half_pair
#print axioms ordered_exchange
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
