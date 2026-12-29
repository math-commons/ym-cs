import UnitNext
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

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {δ t b c μ η γ ξ B K r σ β : ℝ} {s : Rect M N} {m : ℕ}
variable {C Z L : ℝ}
variable {A₁ : Field M → ℝ} {A₂ : Field N → ℝ}
  {J₁ : Laws M} {J₂ : Laws N} {β' : ℝ}

theorem all_plain
    (ht : 0 < τ) (pc : 0 < c) (cb : c < b)
    (budget : FoldBudget l k t c η γ D K μ)
    (start : Launch k t c Z L)
    (hF : 0 < B)
    (ready : ∀ F, B ≤ F → Affordable l a F δ η γ D (2*Z) L σ)
    (base₀ : CutPath l τ t c b δ η γ D k n β A₁ J₁)
    (full₀ : CutPath l τ t c b δ η γ D k n β' A₂ J₂)
    (a₀ : Rect M N) (he : β = β') {T : ℝ} (large : B ≤ T)
    (temp : β ≤ exp (σ*T/2)) (size : SideFloor a T M) :
    Plain a₀ t c (Forest.count N*exp (-(σ*T))) A₁ A₂ J₁ J₂ := by
  induction base₀ generalizing N β' T with
  | start M β =>
    cases full₀ with
    | start N β' =>
      subst β'
      obtain ⟨m,h,y,q,_⟩ := (ready _ large).2.2 a₀ size
      obtain ⟨f,g,u,o⟩ := start a₀ m h y β
      have tight (j : LawIndex) : Track a₀ t c (component (Laws.start M β k) j)
          (component (Laws.start N β k) j) 1 (Forest.count N*exp (-(σ*T))) := by
        obtain ⟨ξ,b₁,x⟩ := o j
        obtain ⟨E,y,z⟩ := x.at_origin b₁ (bare_at_one ..) (bare_at_one ..) pc
        rw [mul_assoc (2:ℝ) Z,mul_assoc (2:ℝ)] at q
        exact ⟨E,y,fun r => ⟨(z r).1.trans q,(z r).2⟩⟩
      exact ⟨⟨f,g,u,fun j => ⟨1,norm_one,tight j⟩⟩,tight⟩
  | @next n M β ε A P B E J W hist positive rad step hs layer ih =>
    cases full₀ with
    | @next n' N β' ε' A' P' B' E' J' W' hist' positive' rad' step' hs' layer' =>
      have g : 0 < (l.val:ℝ) := by positivity
      have k : β = β' := (div_left_inj' g.ne').mp he
      subst β'
      have q : 0 < β := pos_of_mul_pos_left (step.trans_gt g) (sq_nonneg _)
      have a : ε = ε' := by
        have e := mul_left_cancel₀ q.ne' (step.trans step'.symm)
        nlinarith only [e,positive,positive']
      subst ε'
      obtain ⟨m,h,_,_,fit⟩ := (ready _ large).2.2 a₀ size
      have f := hF.trans_le large
      have t := refine_box size l
      have e := le_mul_of_one_le_right f.le (show (1:ℝ) ≤ l.val by exact_mod_cast l.property)
      have t' := follow (ready _ large).1 temp l
      rw [div_mul_cancel₀ _ g.ne'] at t'
      have old := ih hist' (a₀.finer l) rfl (large.trans e) t' t
      have sf := fit _ ((thermal_scale step positive δ).trans_le
        (mul_le_mul_of_nonneg_left temp (sq_nonneg _)))
      rw [mul_assoc σ] at sf
      exact descend_plain a₀ layer layer' ht pc cb h positive (positive.trans_le rad)
        budget.scale (budget.frequency.trans_le budget.rows) budget.log sf old

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
