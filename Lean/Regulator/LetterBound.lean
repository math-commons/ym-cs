import DualVertices

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

theorem letter_row {ι B R U E : Type} [Fintype R] [LinearOrder ι] [NormedAddCommGroup E]
    [MeasurableSpace E] (V : Vertices.Input ι B E ℂ) (P : Parameters)
    (f : B → R × U) (i : Function.Injective f) (cost : ι → R × U → ℝ)
    (n : ∀ x a, 0 ≤ cost x a)
    (t : ∀ x (T : Finset U), ∑ a ∈ univ ×ˢ T, cost x a ≤ P.C)
    (u : ∀ x (a : B), x ∈ V.S a → Real.exp (8*(V.S a).card)*V.charge P a ≤ cost x (f a)) :
    YMCS.CountableRows.Row V P := by
  intro F x
  let T := F.filter fun a => x ∈ V.S a
  have j : T.image f ⊆ univ ×ˢ (T.image fun a => (f a).2) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hb⟩
  have e := sum_le_sum_of_subset_of_nonneg j (fun a _ _ => n x a)
  rw [sum_image i.injOn] at e
  refine le_trans ?_ (e.trans (t x _))
  exact sum_le_sum fun y hy => u x y (mem_filter.mp hy).2

end
end YMCS.Torus.Vacuum.Slice.TwoFields
