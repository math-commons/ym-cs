import ParityDriftSlope
/-!
# The mixed coefficient of the relative source phase
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {t z : ℝ} {k : ℤ}
    {V : SeriesMat l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}
    {G G₁ G₂ G₃ : JointSource l M}
open Conversion YMCS.AnalyticHistory Angular
open YMCS.Degrees YMCS.RootCount YMCS.Vertices YMCS.Occurrence
open YMCS.Torus.ParityClover.Bare
namespace Drift
open TwoFields
variable {m H ξ : ℝ} {s : Scale l m H}
    (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G)
    {u : AngleSlot M → ℝ} {x : Slot l M → ℝ} {ε : ℝ}
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
variable (hu : Propagation.Box u) (hx : Propagation.Box x)

lemma series_sum (hu : Propagation.Box u) (hx : Propagation.Box x) :
    Summable (term G ε x u) := Summable.of_norm_bounded majorant_sum (majorant_le hu hx)

lemma within {I : Type} {v : I → ℝ} (h : Propagation.Box v) (b : |t| ≤ 1) :
    Propagation.Box (t • v) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_one₀ b (abs_nonneg _) (h i)

include hu hx

theorem series_difference (ht : |t| ≤ 1) (nt : t ≠ 0) :
    series G (t*ε) (t • x) (t • u) - series G (t*ε) (t • x) 0 =
      (t:ℂ)^2 * changeAt G ε x u t := by
  have b := within hx ht
  rw [series,series,← (series_sum (within hu ht) b).tsum_sub (series_sum zero_box b),
    changeAt,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [high_scale nt,high_scale nt,low_scale,graded]
  by_cases h : 0 < lo i
  · have k : 2 ≤ hi i + lo i := by have := positive i; omega
    rw [if_pos h,zero_term i h,mul_zero,sub_zero,← mul_assoc,← mul_assoc,← pow_add,
      ← pow_add,Nat.add_sub_of_le k]
  have e : lo i = 0 := by omega
  rw [if_neg h,fixed_term (u:=u) i e]
  simp [e]

theorem change_limit :
    Tendsto (changeAt G ε x u) (𝓝 0) (𝓝 (slope G ε x u 0)) := by
  rw [← change_zero]
  exact graded_limit hu hx _ _

theorem slope_limit :
    Tendsto (slope G ε x u) (𝓝 0) (𝓝 (slope G ε x u 0)) :=
  graded_limit hu hx _ _

theorem slope_norm (ht : |t| ≤ 1) :
    ‖slope G ε x u t‖ ≤ ∑' i, majorant G ε i :=
  tsum_of_norm_bounded majorant_sum.hasSum (graded_le hu hx _ _ ht)

#print axioms series_difference
#print axioms change_limit
#print axioms slope_limit
#print axioms slope_norm
end Drift
end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
end
