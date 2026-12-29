import LoopMarkedPanelTest
/-!
# Fixing a physical slot removes every copy of every tag on that slot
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
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U : Finset (Fin m)) (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)
open NormedSpace
variable (V : Finset (Fin m))

def banned : Set (Fin m) := { j | ∃ k ∈ U, slot e k = slot e j }

lemma key_support : (Square.key U).support = U := by
  ext i
  simp [Finsupp.mem_support_iff,Square.key_at]

lemma eligible (h : misses (banned e U) (Square.key V)) (j : Fin m) (v : j ∈ V) :
    j ∉ banned e U := h j (by rwa [key_support])

lemma separate (h : misses (banned e U) (Square.key V)) : Disjoint U V := by
  exact disjoint_left.mpr fun j u v => eligible e U V h j v ⟨j,u,rfl⟩

lemma pin (h : misses (banned e U) (Square.key V)) :
    Ink.test e (U ∪ V) D = Ink.test e V (Ink.test e U D) := by
  funext i
  have k : localSet e (U ∪ V) i = localSet e U i ∪ localSet e V i := by
    simp [localSet,filter_union]
  unfold Ink.test
  rw [k]
  by_cases y : localSet e V i = ∅
  · rw [y,union_empty]
    simp [Ink.piece]
  obtain ⟨j,w⟩ := nonempty_iff_ne_empty.mpr y
  have u : localSet e U i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k r
    obtain ⟨uj,x⟩ := mem_filter.mp w
    obtain ⟨uk,z⟩ := mem_filter.mp r
    exact eligible e U V h j uj ⟨k,uk,z.trans x.symm⟩
  rw [u,empty_union]
  exact occupied e _ _ _ (nonempty_iff_ne_empty.mpr y)

#print axioms key_support
#print axioms eligible
#print axioms separate
#print axioms pin
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

