import LoopMarkedRodClean
/-!
# The ordered bracket bound pays only for earlier active intersections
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

include b h g q in
theorem Major.bracket (k : Balanced p a (s i)) (x : Disjoint (footprint e U) (s i).hull) :
    ‖act (s i).series (process p a s Q) U - (s i).scalar * process p a s Q U‖ ≤
      10*(s i).cost*impact s i Q * cap s d debt P U := by
  have v := g.occupied U P Q i b h q
  rw [clear p a U s (outside s i Q) (s i) k x (fun _ y => (mem_filter.mp y).2)] at v
  have z : ‖(s i).scalar * process p a s (outside s i Q) U -
      (s i).scalar * process p a s Q U‖ ≤
      (s i).cost * (5*impact s i Q * cap s d debt P U) := by
    rw [norm_sub_rev,← mul_sub,norm_mul]
    exact mul_le_mul (s i).trace (g.discard U P Q i b h q) (norm_nonneg _) (s i).nn
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((s i).scalar * process p a s (outside s i Q) U)
    _).trans ((add_le_add v z).trans (by apply le_of_eq; ring))

lemma impact_mono (h : Q ⊆ P) : impact s i Q ≤ impact s i P := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (s j).nn)
  exact filter_subset_filter _ h

#print axioms Major.bracket
#print axioms impact_mono
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

