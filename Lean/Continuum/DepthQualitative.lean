import DepthVariation

/-! The quantitative single-step estimate follows from qualitative
comparison on a fixed grid, and analyticity in the trial input. -/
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

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
variable {G : Shape}

theorem local_suffices (pt : 0 < p.T) (v : TrialAnalytic p)
    (f : PullTest p) (k : AddTest p) (h : ℕ) : YMCS.Descent.FixedSteps p h := by
  let E := exposure (price p) h
  have a : 0 ≤ price p := by unfold price cellCost; positivity
  have ep : 0 < E := zero_lt_one.trans_le (exposure_one a h)
  let η := (1/8:ℝ)/E
  have m : 0 < η := by unfold η; positivity
  obtain ⟨B₀,lo,c⟩ := high_cutoff pt m
  have np := zero_lt_one.trans_le (p.large.trans lo)
  refine ⟨B₀,η,np.le,m.le,(mul_div_cancel₀ _ ep.ne').le,?_⟩
  intro M B D ε d e
  obtain ⟨δ₁,n₁,p₁,g₁⟩ := f M B (p.T+D) _ (by positivity) (half_pos e)
  obtain ⟨δ₂,n₂,p₂,g₂⟩ := k M B _ (half_pos (half_pos e))
  refine ⟨min δ₁ δ₂,max n₁ n₂,lt_min p₁ p₂,?_⟩
  intro n m j r F i t S S' g g' u u' a b x h₁ h₂ h₃ q
  obtain ⟨j₁,j₂⟩ := max_le_iff.mp j
  obtain ⟨r₁,r₂⟩ := max_le_iff.mp r
  have y := g₁ n m j₁ r₁ F (lo.trans i) t u u' (a-x) b
    ((h₁.sub h₃).weaken (by linarith)) (h₂.weaken (by linarith)) (near_sub q (min_le_left _ _))
  have z := g₂ n m j₂ r₂ F (lo.trans i) t u u'
  obtain ⟨y₁,b₁,e₁⟩ := paired_high v u u' (np.trans_le i) d (by positivity : 0 ≤ η)
    (c F i) h₁ h₂ h₃ pt (q.shrink (min_le_right _ _)) (half_pos e) p₂ z
  exact step_plus u (np.trans_le i) h₃ y.pull b₁ e₁

def RegularInput (p : Setup l τ k) := TrialAnalytic p ∧ PullTest p ∧ AddTest p

lemma Tracing.sufficient (t : Tracing p γ D P H₀) (u : RegularInput p) :
    YMCS.Descent.FixedSteps p H₀ :=
  local_suffices t.positive.1 u.1 u.2.1 u.2.2 _

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
