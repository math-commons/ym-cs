import SiteLog

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ}
variable {K : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}

lemma sum_root (v : Value (J →₀ ℕ)) (X : Coeff N J) :
    ∑ x, evaluate v (root X x) = - evaluate v (TraceSeries.logs X).trace := by
  simp only [root,map_sum,map_neg,sum_neg_distrib,Matrix.trace,Fintype.sum_prod_type,
    Matrix.diag_apply]

lemma detector {U W : Field N} (k : ℤ) {z : ℂ} (h : (dirac U).det * z = (dirac W).det) :
    determinant k U * (if k < 0 then star z else z)^k.natAbs = determinant k W := by
  rw [determinant,determinant,← h,← mul_pow]
  split
  · rw [star_mul,mul_comm]
  · rfl

variable {T S : Input N J} {V : Coeff N J} (b : Base p r K ρ T V)

include b

theorem ratio (h : Fits p b.disk.data.pos.le S 1)
    {v : Value (J →₀ ℕ)} (hv : RealPoint v) {t s : Vacuum.Space N}
    (ht : Reads T v t) (hs : Reads S v s) (k : ℤ) :
    determinant k (chart ρ t) * Complex.exp (∑ x, evaluate v (localLog k ρ T V S x)) =
      determinant k (chart ρ s) := by
  unfold localLog
  rw [level_exp k v hv,sum_root,
    TraceSeries.log_det v (rel_rows b h) (size_nn b.disk) (small b.disk)]
  apply detector
  rw [← det_mul,at_pair b h ht hs]

theorem denominator {v : Value (J →₀ ℕ)} {t : Vacuum.Space N}
    (ht : Reads T v t) (k : ℤ) : determinant k (chart ρ t) ≠ 0 := by
  apply pow_ne_zero
  split
  · exact star_ne_zero.mpr (dirac_unit b ht)
  · exact dirac_unit b ht

theorem exp_ratio (h : Fits p b.disk.data.pos.le S 1)
    {v : Value (J →₀ ℕ)} (hv : RealPoint v) {t s : Vacuum.Space N}
    (ht : Reads T v t) (hs : Reads S v s) (k : ℤ) :
    Complex.exp (∑ x, evaluate v (localLog k ρ T V S x)) =
      determinant k (chart ρ s) / determinant k (chart ρ t) := by
  apply (eq_div_iff (denominator b ht k)).mpr
  rw [mul_comm,ratio b h hv ht hs]


end
end YMCS.Torus.WilsonFree
