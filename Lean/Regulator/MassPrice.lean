import MassWindow
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

def Setup.response (p : Setup l τ k) :=
  Forest.Fold.responseCost p.C₃ p.r (p.t/2) p.s₂.r

def Setup.slope (p : Setup l τ k) (D : ℝ) :=
  gradient p.response p.t₀ (Forest.slope p.C 0 D)

def Setup.base (p : Setup l τ k) := fixedPart p.response (1/8) p.t₀

lemma response_nn (p : Setup l τ k) : 0 ≤ p.response :=
  Forest.Fold.price_nn p.p₃ p.r (p.t/2) p.s₂.disk.data.pos

lemma slope_nn (h : Forest.Prices p.c₀ D) : 0 ≤ p.slope D := by
  have := h.price
  have := p.cost
  have := response_nn p
  have := p.power
  unfold Setup.slope gradient Forest.slope
  positivity

lemma small_tilt (p : Setup l τ k) :
    ∀ᶠ F : ℝ in atTop, 1 ≤ F ∧ p.response/(p.t₀*F^2) ≤ 1/2 := by
  have u : Tendsto (fun F : ℝ => p.response/(p.t₀*F^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop p.power)
  filter_upwards [eventually_ge_atTop 1,u.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1/2))] with F f h using ⟨f,h.le⟩

/-- Only the sure event is tested here. Its auxiliary d places no
constraint on the physical volume and gives no rejection estimate. -/
lemma available (h : Forest.Prices p.c₀ D) (f : 1 ≤ F)
    (s : p.response/(p.t₀*F^2) ≤ 1/2) (b : 0 ≤ V) :
    ∃ B : Comparison.Budget, Admissible B p.response (1/8) p.t₀ (Forest.slope p.C 0 D) F ∧
      B.v = V ∧ B.K = p.base ∧ B.L = p.slope D := by
  have j := response_nn p
  have u := p.power
  have r := slope_nn h
  let B : Comparison.Budget :=
    ⟨1,V,0,0,p.slope D,p.base,2*(p.slope D*V+1),1,le_rfl,le_rfl,le_rfl,r,b,
      by positivity,zero_lt_one,by simp⟩
  have m : 0 ≤ p.base := by unfold Setup.base fixedPart; positivity
  exact ⟨B,⟨zero_lt_one.trans_le f,u,j,by norm_num,s,le_rfl,div_le_self m f⟩,rfl,rfl,rfl⟩

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
