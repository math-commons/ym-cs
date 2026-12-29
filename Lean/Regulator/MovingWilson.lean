import SmallerRate

open Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.WilsonFree
open Vacuum.Angular Vacuum.Germ
open YMCS.LocalTaylor YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.MeanSeries
open YMCS.Evaluation YMCS.SpatialCost YMCS.RowSubstitution YMCS.Ward.Path
noncomputable section
variable {N : Shape} {J : Type} {r K ρ σ : ℝ}

variable (q : Recipe ρ σ) {p : J → Point N 1} {hr : 0 ≤ r}
    {B Y Z : Input N J}

structure Pivot (p : J → Point N 1) (r K : ℝ) (q : Recipe ρ σ) (B : Input N J)
    (V : Coeff N J) : Prop where
  disk : Disk r K ρ
  low : Fits p disk.data.pos.le B (1/2)
  base : Base p r K ρ (combine q B 0) V

theorem pivot_exists (d : Disk r K ρ) (b : Fits p d.data.pos.le B (1/2)) :
    ∃ V, Pivot p r K q B V := by
  have h := (combine_fits q (b.expand (by norm_num : (1/2:ℝ) ≤ 1))
    (zero_fits zero_le_one)).expand (by norm_num : (1/2:ℝ) ≤ 1)
  obtain ⟨V,u⟩ := base_exists d h
  exact ⟨V,d,b,u⟩

def allocation (q : Recipe ρ σ) (k : ℤ) (B : Input N J) (V : Coeff N J) (Y : Input N J) :=
  localLog k ρ (combine q B 0) V (combine q B Y)

variable {q} {V : Coeff N J} (a : Pivot p r K q B V)

lemma allocated_zero (k : ℤ) (x : Site N) : allocation q k B V 0 x = 0 :=
  log_same _ _ _ _ _

include a

theorem allocated_change (k : ℤ) {ε : ℝ} (he : 0 ≤ ε)
    (h : Fits p a.disk.data.pos.le Y (1/2)) (t : Fits p a.disk.data.pos.le Z 1)
    (u : Fits p a.disk.data.pos.le (Y-Z) ε) (x : Site N) :
    cost (w p a.disk.data.pos.le {locate x}) (allocation q k B V Y x - allocation q k B V Z x) ≤
      (k.natAbs:ℝ) * 8 * size r K ρ * ε :=
  site_change a.base (combine_fits q (a.low.expand (by norm_num)) (h.expand (by norm_num)))
    ((combine_fits q (a.low.expand (by norm_num)) t).expand (by norm_num))
    he (combine_diff q he a.low h t u) k x

theorem allocated_cost (k : ℤ) {ε : ℝ} (he : 0 ≤ ε) (le : ε ≤ 1/2)
    (h : Fits p a.disk.data.pos.le Y ε) (x : Site N) :
    cost (w p a.disk.data.pos.le {locate x}) (allocation q k B V Y x) ≤
      (k.natAbs:ℝ) * 8 * size r K ρ * ε := by
  have e := allocated_change a k he (h.expand le) (zero_fits zero_le_one)
    (by rw [sub_zero]; exact h) x
  rwa [allocated_zero,sub_zero] at e

theorem allocated_value (k : ℤ) (h : Fits p a.disk.data.pos.le Y 1)
    {v : Value (J →₀ ℕ)} (hv : RealPoint v)
    {b y : Vacuum.Space N} (hb : Reads B v b) (hy : Reads Y v y) :
    determinant k (moved σ b 0) ≠ 0 ∧ determinant k (moved σ b y) ≠ 0 ∧
    Complex.exp (∑ x, evaluate v (allocation q k B V Y x)) =
      determinant k (moved σ b y) / determinant k (moved σ b 0) := by
  have c := a.low.expand (by norm_num : (1/2:ℝ) ≤ 1)
  have s := (combine_fits q c h).expand (by norm_num : (1/2:ℝ) ≤ 1)
  have f := combine_reads q c (zero_fits zero_le_one) hb (zero_reads v)
  have g := combine_reads q c h hb hy
  obtain ⟨W,t⟩ := base_exists a.disk s
  rw [← result_eq q hb.1 (cube_zero N),← result_eq q hb.1 hy.1]
  exact ⟨denominator a.base f k,denominator t g k,exp_ratio a.base s hv f g k⟩


end
end YMCS.Torus.WilsonFree
