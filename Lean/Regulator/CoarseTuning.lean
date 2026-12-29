import CoarseCharge

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

namespace Coarse

/-- Uniform before choosing the torus, the number of previous
integrations, the expansion or the external alphabet. -/
theorem prepare (C : ℝ) :
    ∃ δ₀ ε : ℝ, 0 < δ₀ ∧ 0 < ε ∧
      ∀ {t δ : ℝ}, 0 < t → t ≤ ε → t ≤ δ → δ ≤ δ₀ →
      ∃ P, Ready s C P ∧ P.t = t ∧ P.δ = δ ∧ P.u = δ₀ := by
  let K := max 1 (max (supportPrice s C) (totalPrice s C))
  let u := highRadius s / (1048576 * K)
  have p : 0 < K := lt_max_of_lt_left zero_lt_one
  have r := highRadius_pos s
  have h : 0 < u := by unfold u; positivity
  refine ⟨u,min (u/8) (packCut l u),h,lt_min (by positivity) (pack_pos l h),?_⟩
  intro t δ ht l₀ b e
  obtain ⟨a,k⟩ := le_min_iff.mp l₀
  have d : t < u := by linarith
  have y : K*u / highRadius s = 1/1048576 := by
    unfold u
    field_simp
  have z := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e p.le) r.le).trans_eq y
  let P : Parameters := ⟨t,highRadius s,u,δ,K,ht,r,d.le,b,
    le_max_left _ _,y.le,z.trans (by norm_num)⟩
  exact ⟨P,⟨⟨rfl,le_max_of_le_right (le_max_left _ _),d⟩,
    le_max_of_le_right (le_max_right _ _),k,by change 6*t < u; linarith,by
      change 6*(K*δ/highRadius s) ≤ 1/4
      linarith⟩,rfl,rfl,rfl⟩

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
