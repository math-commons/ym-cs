import RelativeWilson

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

def root (X : Coeff N J) (x : Site N) :=
  ∑ a : Color × Spin, -(TraceSeries.logs X (x,a) (x,a))

def localLog (k : ℤ) (ρ : ℝ) (T : Input N J) (V : Coeff N J) (S : Input N J) (x : Site N) :=
  level k (root (relative ρ T V S) x)

lemma per_site {D : Coeff N J} {q : ℝ} (h : Rows (actual site p hr) D q) (x : Site N) :
    cost (w p hr {locate x}) (∑ a : Color × Spin, -D (x,a) (x,a)) ≤ 4*q := by
  refine (sumCost _ _ _).trans ?_
  refine (sum_le_sum fun a _ => ?_).trans (b := ∑ _a : Color × Spin, q) ?_
  · exact (at_base p hr (x,a) _).symm.le.trans (atEntry (KernelInverse.negate h) (x,a) (x,a))
  · simp [Color,Spin]

lemma log_same (k : ℤ) (ρ : ℝ) (T : Input N J) (V : Coeff N J) (x : Site N) :
    localLog k ρ T V T x = 0 := by
  have f : reflected (0 : A (J →₀ ℕ)) = 0 := by
    rw [← sub_self (0 : A (J →₀ ℕ)),reflect_sub,sub_self,sub_self]
  simp [localLog,root,relative,TraceSeries.logs,level,f]

variable {T S U : Input N J} {V : Coeff N J} (b : Base p r K ρ T V)

include b

theorem site_cost (h : Fits p b.disk.data.pos.le S 1) (k : ℤ) (x : Site N) :
    cost (w p b.disk.data.pos.le {locate x}) (localLog k ρ T V S x) ≤
      (k.natAbs:ℝ) * 8 * size r K ρ := by
  rw [localLog,level_cost]
  have a := (TraceSeries.sum_log (rel_rows b h) (size_nn b.disk) (small b.disk)).2
  exact (mul_le_mul_of_nonneg_left (per_site a x) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem site_change {ε : ℝ} (h : Fits p b.disk.data.pos.le S (1/2))
    (u : Fits p b.disk.data.pos.le U 1) (e : 0 ≤ ε)
    (diff : Fits p b.disk.data.pos.le (S-U) ε) (k : ℤ) (x : Site N) :
    cost (w p b.disk.data.pos.le {locate x}) (localLog k ρ T V S x - localLog k ρ T V U x) ≤
      (k.natAbs:ℝ) * 8 * size r K ρ * ε := by
  rw [localLog,localLog,← level_sub,level_cost,root,root,← sum_sub_distrib]
  have a := TraceSeries.log_lip (rel_rows b u) (rel_rows b (h.expand (by norm_num)))
    (size_nn b.disk) (small b.disk) (rel_change b h u e diff) (mul_nonneg (size_nn b.disk) e)
  have m := per_site a x
  simp only [Matrix.sub_apply,neg_sub'] at m
  exact (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)).trans_eq (by ring)


end
end YMCS.Torus.WilsonFree
