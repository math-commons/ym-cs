import EraseSlot

open Filter Finset Topology
open scoped Classical
namespace YMCS.SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)

open Real Metric
variable {Y : Type} [PseudoMetricSpace Y] [Finite Y] (q : J → Y) {r : ℝ} (h : 0 ≤ r)
    (x : Y)


omit [PseudoMetricSpace Y] [Finite Y] in
lemma supported (s : Positions J) (a : s ⊆ slots m) :
    (basis s).support ⊆ m.support := by
  intro j hj
  by_contra b
  apply Finsupp.mem_support_iff.mp hj
  rw [basis,Finsupp.finsetSum_apply]
  refine sum_eq_zero fun k hk => Finsupp.single_eq_of_ne ?_
  rintro e
  exact b (e.symm ▸ (mem_sigma.mp (a hk)).1)

lemma weight (z : Σ _ : J, ℕ) (hz : z ∈ slots m) :
    (w q h {q z.1}).val (basis ((slots m).erase z)) ≤
      exp (-r * dist (q z.1) x) * (w q (add_nonneg h h) {x}).val m := by
  let U := ({x} : Set Y) ∪ q '' (m.support : Set J)
  let V := ({q z.1} : Set Y) ∪ q '' ((basis ((slots m).erase z)).support : Set J)
  have b : q z.1 ∈ U := Or.inr ⟨_,(mem_sigma.mp hz).1,rfl⟩
  have e : V ⊆ U := by
    rintro y (rfl|⟨j,k,rfl⟩)
    · exact b
    exact Or.inr ⟨j,supported m _ (erase_subset _ _) k,rfl⟩
  change exp (r*diam V) ≤ _ * exp ((r+r)*diam U)
  rw [← exp_add,exp_le_exp]
  have f := dist_le_diam_of_mem (Set.toFinite U).isBounded b (show x ∈ U from Or.inl rfl)
  nlinarith [diam_mono e (Set.toFinite U).isBounded]

end
end YMCS.SeriesGradient
