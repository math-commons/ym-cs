import JacobianMatrix
open Filter Finset Topology
open scoped Classical
namespace YMCS.Jacobian
open SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
open ImplicitRows
variable {I J Y : Type} [Fintype I] [Fintype J]
    [PseudoMetricSpace Y] [Finite Y] (p : I → Y) (q : J → Y) {r d : ℝ} (h : 0 ≤ r)
  {N : I → Series (I ⊕ J)} {T : (I ⊕ J) → Series J}

omit [Fintype I] [Fintype J] in
lemma read_series {K : Type} (V : J → Series K) (b : ∀ i, ‖V i‖ ≤ 1)
    {v : K → ℝ} {w : J → ℝ} (hv : ∀ i, |v i| ≤ 1) (hw : ∀ i, |w i| ≤ 1)
    (e : ∀ i, evaluate (unitPoint v hv) (V i) = (w i:ℂ)) (F : Series J) :
    evaluate (unitPoint v hv) (subst F V) = evaluate (unitPoint w hw) F := by
  refine AbsoluteComposition.eval (fun _ => ()) le_rfl Set.univ (fun _ => ()) F V
    (fun _ => Set.mem_univ _) (fun i => by rw [flat]; exact b i) _ _ ?_
  intro i
  rw [unitPoint,unitPoint,Occurrence.point]
  exact e i

lemma read_matrix (N : I → Series (I ⊕ J))
    (t : Rows (Sum.elim p q) q h (1/2) T)
    {u : J → ℝ} {v : I ⊕ J → ℝ}
    (hu : ∀ j, |u j| ≤ 1) (hv : ‖v‖ < 1/2)
    (e : ∀ j, evaluate (unitPoint u hu) (T j) = (v j:ℂ)) (i k : I) :
    evaluate (unitPoint u hu) (matrix N T i k) =
      fderiv ℝ (evaluateReal (N i)) v (Pi.single (Sum.inl k) 1) := by
  have m : (1/2:ℝ) • (2:ℝ) • v = v := by rw [smul_smul]; norm_num
  have w (i) : |((2:ℝ) • v) i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have y (j) : evaluate (unitPoint u hu) (((2:ℝ) • T) j) = (((2:ℝ) • v) j:ℂ) := by
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,e,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]
  rw [matrix,read_series _ (row_norm _ _ _ _ (twice p q h t)) hu w y,
    real_read _ _ _ w (by rwa [m]),m]
  congr 1
  ext j
  by_cases hj : j = Sum.inl k <;> simp [hj]

end
end YMCS.Jacobian
