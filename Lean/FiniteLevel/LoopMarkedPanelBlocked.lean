import LoopMarkedPanelPin
/-!
# Impossible double bookings vanish before estimating absolute sums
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

lemma duplicate (j k : Fin m) (x : j ∈ U) (y : k ∈ U) (z : j ≠ k)
    (h : slot e k = slot e j) : weighted p a e U D = 0 := by
  apply weighted_zero p a e U D (slot e j)
  unfold Ink.test
  let S := localSet e U (slot e j)
  have u : j ∈ S := (local_mem _ _ _).mpr x
  have v : k ∈ S.erase j := mem_erase.mpr ⟨z.symm,mem_filter.mpr ⟨y,h⟩⟩
  have b := Ink.twice e (S.erase j) j (D (slot e j)) ⟨k,v⟩ (notMem_erase _ _)
  rwa [insert_erase u] at b

lemma dirty (h : Disjoint U V) (k : ¬ misses (banned e U) (Square.key V)) :
    weighted p a e (U ∪ V) D = 0 := by
  unfold misses at k
  rw [key_support] at k
  push Not at k
  obtain ⟨j,x,y,z,q⟩ := k
  exact duplicate p a e _ D j y (mem_union_right _ x) (mem_union_left _ z)
    (by intro r; exact disjoint_left.mp h z (r ▸ x)) q

lemma clean (h : misses (banned e U) (Square.key V)) :
    weighted p a e (U ∪ V) D = a^U.card * weighted p a e V (Ink.test e U D) := by
  rw [weighted,weighted,card_union_of_disjoint (separate e U V h),pow_add,
    pin e U D V h,mul_assoc]

#print axioms duplicate
#print axioms dirty
#print axioms clean
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

