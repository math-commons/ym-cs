import CommonDisk
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

open WilsonFree

theorem high_scale (l : ℕ+) {m H : ℝ} (p : 0 < m) (k : 0 < H) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r*(1/l.val) ∧
    ∀ b, 0 < b → ∃ a : Scale l m H, a.r = s ∧ 0 < scaleHigh a ∧ scaleHigh a ≤ b := by
  obtain ⟨x⟩ := choose_scale l p k
  let s := min x.r (r*(1/l.val))
  have hs : 0 < s := lt_min x.disk.data.pos (by positivity)
  have ds := WilsonFree.smaller x.disk hs (min_le_left _ _)
  refine ⟨s,hs,min_le_right _ _,?_⟩
  intro b hb
  obtain ⟨c,v,f⟩ := recipe_exists x.recipe.pos
  let σ := min c (b/x.limit)
  have u := x.scale_pos
  have y : 0 < σ := lt_min v (by positivity)
  obtain ⟨t⟩ := f σ y (min_le_left _ _)
  obtain ⟨η,j⟩ := chart_size y
  let a : Scale l m H := ⟨x.α,x.decay,s,x.K,x.ρ,σ,η,ds,t,j,
    (min_le_left _ _).trans x.rate,x.outer⟩
  refine ⟨a,rfl,positive_high a,?_⟩
  exact (mul_le_mul_of_nonneg_left (show allowed a ≤ x.limit from min_le_left _ _) y.le).trans
    ((le_div_iff₀ u).mp (min_le_right _ _))

theorem high_fit {η₀ η : ℝ} (hp : 0 < η₀) (p : 0 < t) (a : η₀ ≤ η)
    {u E : ℝ} (q : 0 < u) (v : u ≤ (4*η₀*t)/(6*(|E|+1))) :
    0 < u/(4*η*t) ∧ 3*E*(u/(4*η*t)) ≤ 1/2 := by
  have i : 0 < η := hp.trans_le a
  have h := (le_div_iff₀ (by positivity : 0 < 6*(|E|+1))).mp v
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity : 0 < 4*η*t) (by norm_num)]
  exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self E) q.le,
    mul_le_mul_of_nonneg_right a p.le]⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
