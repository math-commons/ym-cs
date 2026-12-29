import HalfSlope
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

omit [Fintype J] in
lemma keep (z : Σ _ : J, ℕ) (hz : z ∈ slots m) :
    (w q h {x,q z.1}).val (basis ((slots m).erase z)) ≤ (w q h {x}).val m := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ h
  apply Metric.diam_mono _ (Set.toFinite _).isBounded
  rintro y ((rfl|e)|⟨j,a,rfl⟩)
  · exact Or.inl rfl
  · rw [Set.mem_singleton_iff] at e
    exact Or.inr ⟨_,(mem_sigma.mp hz).1,e.symm⟩
  exact Or.inr ⟨_,supported m _ (erase_subset _ _) a,rfl⟩

theorem price :
    ∑ i, cost (w q h {x,q i}) (halfTerm F m i) ≤ (w q h {x}).val m * ‖entry m F‖ := by
  let B := (w q h {x}).val m * ‖entry m F‖
  refine (sum_le_sum fun i _ => sumCost _ _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => B*(1/2:ℝ)^((slots m).card-1)) ?_).trans ?_
  · intro z hz
    rw [sum_eq_single z.1]
    · rw [halfPiece,if_pos rfl,halfWord,atomCost,norm_mul,norm_pow,← card_erase_of_mem hz,
        show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
      exact (mul_le_mul_of_nonneg_right (keep m q h x z hz) (by positivity)).trans_eq
        (by unfold B; ring)
    · intro j _ e
      rw [halfPiece,if_neg (Ne.symm e),zeroCost]
    simp
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_of_le_one_right (mul_nonneg (pos _ _) (norm_nonneg _)) (SeriesGradient.charge _)

end
end YMCS.Jacobian
