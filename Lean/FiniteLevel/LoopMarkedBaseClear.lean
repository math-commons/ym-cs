import LoopMarkedBaseRemove
/-!
# Clear the necessary interval against the discounted price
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

variable {B : ℝ}
variable {p a s J d level debt} (b : Budget p a s J d level debt) (h : P ⊆ J)
    (g : Advanced p a s d debt B P) (q : Q ⊆ P)

include b h g q in
lemma Advanced.discard :
    ‖process p a s Q U - process p a s (outside s i Q) U‖ ≤
      5*impact s i Q * rebated s d debt B P U := by
  let R := Q.filter (fun j => ¬ Disjoint (s j).body (s i).hull)
  have t : outside s i Q ∪ R = Q := filter_union_filter_not_eq _ _
  have y : Disjoint (outside s i Q) R :=
    disjoint_left.mpr fun _ u v => (mem_filter.mp v).2 (mem_filter.mp u).2
  have k := g.erase U P (outside s i Q) b h R (by rwa [t]) y
  rwa [t] at k

include b h g q in
lemma Advanced.occupied:
    ‖act (s i).series (process p a s Q) U -
      act (s i).series (process p a s (outside s i Q)) U‖ ≤
      (s i).cost * (5*impact s i Q * rebated s d debt B P U) := by
  rw [← act_sub]
  have nn := impact_nn s Q i
  have u := rebate_pos U s P d debt B
  have x : 0 ≤ 5*impact s i Q * rebated s d debt B P U := by positivity
  refine le_trans (act_bound U _ _ x ?_) (mul_le_mul_of_nonneg_right (s i).bound x)
  intro V
  exact (g.discard (U ∪ V) P Q i b h q).trans
    (mul_le_mul_of_nonneg_left (b.rebate_union U V P h) (by positivity))

include b h g q in
theorem Advanced.bracket (k : Balanced p a (s i)) (x : Disjoint (footprint e U) (s i).hull) :
    ‖act (s i).series (process p a s Q) U - (s i).scalar * process p a s Q U‖ ≤
      10*(s i).cost*impact s i Q * rebated s d debt B P U := by
  have v := g.occupied U P Q i b h q
  rw [clear p a U s (outside s i Q) (s i) k x (fun _ y => (mem_filter.mp y).2)] at v
  have z : ‖(s i).scalar * process p a s (outside s i Q) U -
      (s i).scalar * process p a s Q U‖ ≤
      (s i).cost * (5*impact s i Q * rebated s d debt B P U) := by
    rw [norm_sub_rev,← mul_sub,norm_mul]
    exact mul_le_mul (s i).trace (g.discard U P Q i b h q) (norm_nonneg _) (s i).nn
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((s i).scalar * process p a s (outside s i Q) U)
    _).trans ((add_le_add v z).trans (by apply le_of_eq; ring))

#print axioms Advanced.discard
#print axioms Advanced.occupied
#print axioms Advanced.bracket
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

