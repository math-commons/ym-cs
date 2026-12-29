import JacobianPrice
open Filter Finset Topology
open scoped Classical
namespace YMCS.Jacobian
open SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)


open Real Metric
variable {Y : Type} [PseudoMetricSpace Y] [Finite Y] (q : J → Y) {r : ℝ} (h : 0 ≤ r)
    (x : Y)

lemma limit :
    (∀ j, Summable (fun m => halfTerm F m j)) ∧
    (∑ j, cost (w q h {x,q j}) (row F j)) ≤ cost (w q h {x}) F := by
  let B := fun j m => cost (w q h {x,q j}) (halfTerm F m j)
  have b (j m) : 0 ≤ B j m := SpatialCost.nonneg _ _
  have c := SpatialCost.converges (w q h {x}) F
  have t (j) : Summable (B j) := Summable.of_nonneg_of_le (b j) (fun m =>
    (single_le_sum (f := fun k => B k m) (fun k _ => b k m) (mem_univ j)).trans
      (price F m q h x)) c
  have a (j) : Summable (fun m => halfTerm F m j) :=
    (t j).of_norm_bounded (fun _ => boundNorm _ _)
  refine ⟨a,(sum_le_sum (g := fun j => ∑' m, B j m) ?_).trans ?_⟩
  · intro j _
    exact sumLimit _ (a j).hasSum (t j).hasSum (b j) (fun _ => le_rfl)
  rw [← Summable.tsum_finsetSum (fun j _ => t j)]
  exact (summable_sum (fun j _ => t j)).tsum_le_tsum (fun m => price F m q h x) c

theorem real_read (b : ∀ j, |u j| ≤ 1) (a : ‖(1/2:ℝ) • u‖ < 1/2) :
    evaluate (unitPoint u b) (row F i) =
      fderiv ℝ (evaluateReal F) ((1/2:ℝ) • u) (Pi.single i 1) := by
  rw [(derivative F _ a).fderiv]
  have t := (limit F (fun _ => ()) (le_refl (0:ℝ)) ()).1 i
  have c := t.hasSum.map (test (unitPoint u b)) (test _).continuous
  let L := ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1 : J → ℝ)
  have d := (sum_slopes F _ a.le).hasSum.map L L.continuous
  exact c.unique (d.congr_fun fun m => half_eval F m i u b)

end
end YMCS.Jacobian
