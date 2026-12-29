import CloverShellAcceptedCover
/-! Keep the exact exponential margin in the stopping budget so that all intermediate layers can be weighted. -/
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

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}


open YMCS.Marked.Shell.MarkFlow (Proportional Guided proportional_of_cost)
variable {H₀ : ℕ} {P D₁ : ℝ}

lemma weighted_saving (hl : 2 ≤ l.val) (p : Setup l τ k)
    (pr : Forest.Prices p.c₀ D) (r : 0 < d) :
    ∃ V : ℝ, 0 < V ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ F : ℝ in atTop, ∀ v : ℝ, 0 ≤ v → v ≤ V →
        ∃ u : Comparison.Budget, u.η = u.d/4 ∧ Saving p D d v F A u := by
  obtain ⟨V,v,h⟩ := small_range p pr r
  refine ⟨V,v,?_⟩
  intro A g
  filter_upwards [small_tilt p,higher (log 2) (show 0 < d/4 by positivity),
    higher (A*V+p.base) (show 0 < d/32 by positivity),
    higher 2 (show 0 < d/32 by positivity)]
    with F t l₀ a threshold w y z
  obtain ⟨b,e,c⟩ := h w y z
  have l₁ : (2:ℝ) ≤ l.val := by exact_mod_cast hl
  let u : Comparison.Budget :=
    ⟨l.val-1,w,rateCost l p.C₂ p.C₃,0,p.slope D,p.base,d,d/4,by linarith only [l₁],
      (cost_pos l p.p₂ p.p₃).le,le_rfl,slope_nn pr,y,r.le,by positivity,b⟩
  have j := response_nn p
  have o := p.power
  have x : 0 ≤ p.base := by unfold Setup.base fixedPart; positivity
  have f := zero_lt_one.trans_le t.1
  refine ⟨u,rfl,⟨f,o,j,by norm_num,t.2,le_rfl,div_le_self x t.1⟩,rfl,rfl,
    show 1+((l.val:ℝ)-1) ≤ l.val by linarith,le_rfl,⟨f,l₀⟩,?_,threshold,?_,rfl⟩
  · change A*w + 15*p.transport*w*F +
      (p.base - d/4*F - (p.transport*w*F - 2*0/F)) ≤ _
    rw [mul_zero,zero_div,sub_zero]
    linarith only [a,mul_le_mul_of_nonneg_left z g,mul_le_mul_of_nonneg_right e f.le,threshold]
  linarith only [a,mul_le_mul_of_nonneg_left z g,mul_le_mul_of_nonneg_right c f.le]



end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

