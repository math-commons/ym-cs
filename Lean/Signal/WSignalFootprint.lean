import LoopMarkedQuietBounds
/-!
# Two new occupied Wilson slots suffice per cross pair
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

namespace Rod
open Panel
variable {m n : ℕ} {e : Fin m → Fin n × Color × Color}
  {ι : Type} {s : ι → Piece e} {J : Finset ι}
  {d : ℕ+} {level : ι → ℕ} {debt : ι → ℝ}
  {p : Rule n} {M : ℝ} {F : Series (Fin m)}

def TwoSlots (e : Fin m → Fin n × Color × Color) (F : Series (Fin m)) :=
  ∀ U : Finset (Fin m), entry (Square.key U) F ≠ 0 → (footprint e U).card ≤ 2

lemma thin_sum {Q : Finset ι} (h : ∀ i ∈ Q, (s i).body.card ≤ 2) :
    TwoSlots e (∑ i ∈ Q, (s i).series) := by
  intro U k
  by_contra b
  apply k
  change projection (Square.key U) _ = 0
  rw [map_sum]
  apply sum_eq_zero
  intro i w
  by_contra x
  exact b (((s i).exactly U x).symm ▸ h i w)

lemma TwoSlots.act (a : TwoSlots e F) (U : Finset (Fin m)) (g : States m)
    {B : ℝ} (nn : 0 ≤ B) (h : ∀ V, (footprint e V).card ≤ (footprint e U).card + 2 →
      ‖g V‖ ≤ B) :
    ‖Rod.act F g U‖ ≤ ‖F‖ * B := by
  let T := univ.filter (fun V : Finset (Fin m) => Disjoint U V)
  have b := AbsoluteSeries.selection F (T.image Square.key)
  rw [sum_image Square.key_unique.injOn] at b
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right b nn))
  rw [sum_mul]
  apply sum_le_sum
  intro V _
  rw [norm_mul]
  by_cases v : entry (Square.key V) F = 0
  · simp [v]
  refine mul_le_mul_of_nonneg_left (h _ ?_) (norm_nonneg _)
  rw [enlarged]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (a V v) _)

lemma Budget.shrink (t : Budget p (Panel.factor d) s J d level debt)
    {Q : Finset ι} (h : Q ⊆ J) : Budget p (Panel.factor d) s Q d level debt := by
  refine ⟨fun i x => t.small i (h x),fun j =>
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => toll_nn s i j)).trans
      (t.incidence j),?_⟩
  intro i x
  rcases t.paid i (h x) with y | ⟨y,z⟩
  · exact Or.inl y
  refine Or.inr ⟨y, le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (impact_mono _ _ i ?_) (mul_nonneg (by norm_num)
      (s i).nn))) z⟩
  exact filter_subset_filter _ h

#print axioms TwoSlots
#print axioms thin_sum
#print axioms TwoSlots.act
#print axioms Budget.shrink
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
