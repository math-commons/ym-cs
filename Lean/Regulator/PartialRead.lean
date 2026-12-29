import PartialPrice

open Filter Finset Topology
open scoped Classical
namespace YMCS.SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)


lemma quarter (h : ∀ i, |u i| ≤ 1) :
    ‖(1/4:ℝ) • u‖ < 1/2 := by
  have a : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by
    rw [Real.norm_eq_abs]; exact h j)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  linarith

lemma window (h : ∀ i, |u i| ≤ 1) :
    ∀ᶠ y in 𝓝 ((1/4:ℝ) • u), ∀ j, |y j| ≤ 1 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (quarter u h))]
    with y hy
  exact fun j => (norm_le_pi_norm y j).trans ((le_of_lt hy).trans (by norm_num))

theorem partial_read (h : ∀ i, |u i| ≤ 1) :
    evaluate (unitPoint u h) (partialRow F i) =
      fderiv ℝ (evaluateReal F) ((1/4:ℝ) • u) (Pi.single i 1) := by
  rw [(derivative F _ (quarter u h)).fderiv]
  have b := (partial_bound F i (fun _ => ()) (le_refl (0:ℝ)) ()).1
  have c := b.hasSum.map (test (unitPoint u h)) (test _).continuous
  let L := ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1 : J → ℝ)
  have d := (sum_slopes F _ (quarter u h).le).hasSum.map L L.continuous
  exact c.unique (d.congr_fun fun m => partial_eval F m i u h)

end
end YMCS.SeriesGradient
