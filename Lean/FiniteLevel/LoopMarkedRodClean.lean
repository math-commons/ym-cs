import LoopMarkedRodErase
/-!
# Simultaneous clearing for the occupied and unoccupied terms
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
variable {p a s J d level debt} (b : Budget p a s J d level debt) (h : P ⊆ J)
    (g : Major p a s d debt P) (q : Q ⊆ P)

def outside (s : ι → Piece e) (i : ι) (Q : Finset ι) :=
  Q.filter (fun j => Disjoint (s j).body (s i).hull)

include b h g q in
lemma Major.discard :
    ‖process p a s Q U - process p a s (outside s i Q) U‖ ≤
      5*impact s i Q * cap s d debt P U := by
  let R := Q.filter (fun j => ¬ Disjoint (s j).body (s i).hull)
  have t : outside s i Q ∪ R = Q := filter_union_filter_not_eq _ _
  have y : Disjoint (outside s i Q) R :=
    disjoint_left.mpr fun _ u v => (mem_filter.mp v).2 (mem_filter.mp u).2
  have k := g.erase U P (outside s i Q) b h R (by rwa [t]) y
  rwa [t] at k

include b h g q in
lemma Major.occupied :
    ‖act (s i).series (process p a s Q) U -
      act (s i).series (process p a s (outside s i Q)) U‖ ≤
      (s i).cost * (5*impact s i Q * cap s d debt P U) := by
  rw [← act_sub]
  have nn := impact_nn s Q i
  have u := cap_pos U s P d debt
  have x : 0 ≤ 5*impact s i Q * cap s d debt P U := by positivity
  refine le_trans (act_bound U _ _ x ?_) (mul_le_mul_of_nonneg_right (s i).bound x)
  intro V
  exact (g.discard (U ∪ V) P Q i b h q).trans
    (mul_le_mul_of_nonneg_left (b.cap_union U V P h) (by positivity))

#print axioms outside
#print axioms Major.discard
#print axioms Major.occupied
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

