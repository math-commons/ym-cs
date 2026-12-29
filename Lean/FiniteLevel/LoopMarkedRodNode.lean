import LoopMarkedPanelError
/-!
# A continuous linear test at prescribed occupied tags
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

def dot (U : Finset (Fin m)) : Series (Fin m) := atom (Square.key U) 1
def node : Series (Fin m) →L[ℝ] ℂ :=
  (Panel.decode p a e 1).comp ((ContinuousLinearMap.mul ℝ _) (dot U))

lemma exact_node : node p a e U F = Panel.decode p a e 1 (atom (Square.key U) 1 * F) := rfl

lemma baseline : node p a e U 1 = Panel.weighted p a e U 1 := by
  rw [exact_node,mul_one,Panel.decode,collect_eval,sum_eq_single_of_mem U (mem_univ _) _,
    readAtom,if_pos rfl,mul_one]
  intro V _ q
  rw [readAtom,if_neg (fun x => q (Square.key_unique x.symm)),mul_zero]

lemma dot_compose (h : Disjoint U V) : dot U * dot V = dot (U ∪ V) := by
  rw [dot,dot,dot,atom_mul,one_mul,Square.key,Square.key,Square.key,sum_union h]

lemma node_join (h : Disjoint U V) :
    node p a e U (dot V * F) = node p a e (U ∪ V) F := by
  change Panel.decode p a e 1 (dot U * _) = Panel.decode p a e 1 (dot _ * F)
  rw [← mul_assoc,dot_compose U V h]

#print axioms exact_node
#print axioms baseline
#print axioms dot_compose
#print axioms node_join
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

