import ComposeLinks

open Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.WilsonFree
open Vacuum.Angular Vacuum.Germ
open YMCS.LocalTaylor YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.MeanSeries
open YMCS.Evaluation YMCS.SpatialCost YMCS.RowSubstitution YMCS.Ward.Path
noncomputable section
variable {N : Shape} {J : Type} {r K ρ σ : ℝ}

lemma cost_le {M : Type} [AddCommMonoid M] (u v : Weight M)
    (h : ∀ i, u.val i ≤ v.val i) (X : A M) : cost u X ≤ cost v X :=
  (SpatialCost.converges _ _).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right (h i)
    (norm_nonneg _)) (SpatialCost.converges _ _)

lemma lower_rate {s : ℝ} (lo : 0 ≤ s) (le : s ≤ r) {p : J → Point N 1}
    {a : ℝ} {V : Coeff N J} {hr : 0 ≤ r} (h : KernelRows.Rows (actual site p hr) V a) :
    KernelRows.Rows (actual site p lo) V a := by
  intro i
  refine (sum_le_sum fun j _ => cost_le _ ((actual site p hr).edge i j) ?_ (V i j)).trans (h i)
  intro m
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right le Metric.diam_nonneg)

lemma slower {s : ℝ} (h : Warrant r K) (a : 0 < s) (b : s ≤ r) : Warrant s K := by
  refine ⟨a,b.trans h.sm,h.bound,?_⟩
  intro N J p
  obtain ⟨V,c,d,f⟩ := h.available N p
  exact ⟨V,c,d,lower_rate a.le b f⟩

lemma smaller {s : ℝ} (u : Disk r K ρ) (a : 0 < s) (b : s ≤ r) : Disk s K ρ := by
  refine ⟨slower u.data a b,u.hp,u.hs,le_trans ?_ u.tiny⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (by norm_num)) u.hp) u.data.bound.le

lemma choose_disk {R : ℝ} (a : 0 < R) : ∃ r K ρ, 0 < ρ ∧ ρ ≤ R ∧ Disk r K ρ := by
  obtain ⟨r,K,h⟩ := uniform_propagator
  obtain ⟨ρ,p,d⟩ := disk_size h
  have e := lt_min a p
  exact ⟨r,K,min R ρ,e,min_le_left _ _,d _ e.le (min_le_right _ _)⟩


end
end YMCS.Torus.WilsonFree
