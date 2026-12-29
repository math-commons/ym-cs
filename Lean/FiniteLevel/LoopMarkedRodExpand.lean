import LoopMarkedRodClash
/-!
# Exact contact recursion for tensor activities on a fixed footprint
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

lemma node_sum :
    node p a e U (F*G) =
      ∑ V : Finset (Fin m) with Disjoint U V,
        entry (Square.key V) F * node p a e (U ∪ V) G := by
  have h : node p a e U (F*G) = Panel.decode p a e 1 (F*(atom (Square.key U) 1 * G)) := by
    rw [exact_node,mul_left_comm]
  rw [h,contact_sum]
  symm
  refine Eq.trans ?_ (sum_subset (filter_subset (fun V => Disjoint U V) univ) ?_)
  · apply sum_congr rfl
    intro V q
    rw [← node_join p a e U V G (mem_filter.mp q).2,exact_node,dot,mul_left_comm]
  intro V h k
  have x : ¬ Disjoint U V := fun q => k (mem_filter.mpr ⟨h,q⟩)
  rw [mul_left_comm (atom _ _),← exact_node]
  exact mul_eq_zero_of_right _ (node_overlap _ _ _ _ _ _ x)

def lives (S : Finset (Fin n)) : Prop :=
  ∀ V, entry (Square.key V) F ≠ 0 → footprint e V = S

variable {S : Finset (Fin n)}

lemma conflict (h : lives e F S) (w : ¬ Disjoint (footprint e U) S) :
    node p a e U (F*G) = 0 := by
  rw [node_sum]
  apply sum_eq_zero
  intro V k
  by_cases y : entry (Square.key V) F = 0
  · rw [y,zero_mul]
  rw [← node_join p a e U V G (mem_filter.mp k).2]
  exact mul_eq_zero_of_right _ (node_busy _ _ _ _ _ _ (by rwa [h V y]))

#print axioms node_sum
#print axioms lives
#print axioms conflict
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

