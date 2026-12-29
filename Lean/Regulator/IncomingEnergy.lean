import FullInputEnergy
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

def incomingLinks (l : ℕ+) (M : Shape) (z : ℝ) (G : Dens (fine l M)) : Densities l M :=
  fun j => if j.2 = 0 then subst (G j.1) (toFree l M z) else 0

theorem links_paid {G : Dens (fine l M)} (hl : 2 ≤ l.val)
    (p : 0 < b) (e : b ≤ 1) (kk : 0 ≤ K) (k : pays hr K G) (i : Edge l M) :
    cost (w (marks l M) (add_nonneg hr hr) {scaledSite l i.1}) (incomingLinks l M b G i) ≤ K := by
  rw [incomingLinks]
  split
  · have g := AbsoluteComposition.move (marks l M) (add_nonneg hr hr)
      (fineMark (fine l M)) hr {locate i.1} (Propagation.rescale l M) (G i.1) (toFree l M b)
      (short hr hl) (free_price hr l M p e)
    rw [Set.image_singleton] at g
    exact g.trans (k i.1)
  · rw [zeroCost]
    exact kk

theorem insert_raw (A₀ : Paid hr K y β A) (hl : 2 ≤ l.val)
    (ky : 0 < y) (kb : 0 < b) (le : b ≤ y) (kk : 0 ≤ K) :
    ∃ L : Densities l M, ScoreRows.incoming β b A L ∧
      ∀ i, cost (w (marks l M) (add_nonneg hr hr) {scaledSite l i.1}) (L i) ≤ K := by
  obtain ⟨G,p,u⟩ := A₀
  have s := div_pos kb ky
  have m := (div_le_one ky).mpr le
  refine ⟨_,?_,links_paid hl s m kk p⟩
  intro v hv
  have w := free_point s m v hv
  have t : ∀ i, ‖toFree l M (b/y) i‖ ≤ 1 :=
    ImplicitRows.row_norm _ _ _ _ (free_price hr l M s m)
  have a := apply_rows t hv w (on_angles v hv)
  have b₀ := u _ w
  rw [Fintype.sum_prod_type]
  simp only [incomingLinks]
  have eq : atField y ((b/y) • unpack (fill (jointCL l M v).2)) =
      fill (b • (jointCL l M v).2) := by
    rw [atField,map_smul,assemble_unpack,smul_smul,mul_div_cancel₀ _ ky.ne',fill_scale]
  rw [eq] at b₀
  refine Eq.trans ?_ b₀
  unfold YMCS.SeriesGradient.total
  refine sum_congr rfl fun i _ => ?_
  rw [← a (G i),eval_eq _ _ hv]
  rw [sum_eq_single (0:Axis)]
  · simp
  · intro j _ f; simp [f]
  · simp

end
end YMCS.Torus.Vacuum.Slice.Continuation
