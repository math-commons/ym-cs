import CloverShellStationPatch
/-! A nonconstant word costs no more than any one of its factors on the closed polydisk. -/
set_option autoImplicit false
open Filter Finset
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
noncomputable section
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y] {p : J → Y}
  {r a : ℝ} {x : Y}

lemma pick_factor (u : J → ℝ) (h : ∀ i, |u i| ≤ 1) {m : J →₀ ℕ} {j : J}
    (b : j ∈ m.support) :
    ‖(unitPoint u h).atM m‖ ≤ |u j| := by
  have t : Finsupp.single j 1 ≤ m := by
    intro i
    by_cases a : j = i
    · subst i
      rw [Finsupp.single_eq_same]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp b)
    rw [Finsupp.single_eq_of_ne (Ne.symm a)]
    exact Nat.zero_le _
  have v : (unitPoint u h).atM (Finsupp.single j 1) = u j := by
    simp [unitPoint,Occurrence.character,Occurrence.power]
  have e := (unitPoint u h).prod (Finsupp.single j 1) (m - Finsupp.single j 1)
  rw [add_tsub_cancel_of_le t,v] at e
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ((unitPoint u h).le _)

end
end YMCS.Torus.Vacuum.Forest
