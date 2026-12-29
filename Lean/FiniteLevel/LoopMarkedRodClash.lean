import LoopMarkedRodNode
/-!
# A second tag at any physical slot vanishes with arbitrary spectators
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

def footprint := U.image (slot e)

lemma enlarged : footprint e (U ∪ V) = footprint e U ∪ footprint e V := image_union _ _

lemma node_twice (j k : Fin m) (x : j ∈ U) (y : k ∈ U) (z : j ≠ k)
    (h : slot e k = slot e j) : node p a e U F = 0 := by
  rw [exact_node,vacant]
  apply sum_eq_zero
  intro V _
  rw [duplicate p a e _ _ j k (mem_union_left _ x) (mem_union_left _ y) z h,zero_mul]

lemma node_overlap (h : ¬ Disjoint U V) : node p a e U (dot V * F) = 0 := by
  rw [exact_node,dot,← mul_assoc,atom_mul,Panel.decode,collect_eval]
  obtain ⟨j,x,y⟩ := Finset.not_disjoint_iff.mp h
  apply sum_eq_zero
  intro W _
  have q : ¬ Square.key U + Square.key V ≤ Square.key W := by
    intro k
    have b := k j
    simp only [Finsupp.add_apply,Square.key_at,if_pos x,if_pos y] at b
    split at b <;> omega
  rw [High.atom_part,if_neg q,mul_zero]

lemma node_busy (h : ¬ Disjoint (footprint e U) (footprint e V)) :
    node p a e U (dot V * F) = 0 := by
  by_cases k : Disjoint U V
  · rw [node_join _ _ _ _ _ _ k]
    obtain ⟨i,x,y⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨u,w,q⟩ := mem_image.mp x
    obtain ⟨v,z,r⟩ := mem_image.mp y
    exact node_twice p a e _ F u v (mem_union_left _ w) (mem_union_right _ z)
      (by intro f; exact disjoint_left.mp k w (f.symm ▸ z)) (r.trans q.symm)
  exact node_overlap _ _ _ _ _ _ k

#print axioms enlarged
#print axioms node_twice
#print axioms node_overlap
#print axioms node_busy
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

