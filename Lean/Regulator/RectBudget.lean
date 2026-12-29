import RectResult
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


/-- A first-failure allowance in the normalization at the stopping grid. -/
structure Saving (p : Setup l τ k) (D d V F A : ℝ) (u : Comparison.Budget) : Prop where
  tests : Admissible u p.response (1/8) p.t₀ (Forest.slope p.C 0 D) F
  rate : u.d = d
  volume : u.v = V
  grow : 1 + u.a ≤ l.val
  charge : rateCost l p.C₂ p.C₃ ≤ u.C
  room : u.large F
  margin : A*V + 15*p.transport*V*F + u.cap F ≤ -(d/8*F)
  min_size : 2 ≤ d/32*F
  normalized : p.base + A*V + p.rate D * V * F ≤ d/16*F
  mass : u.K + u.L*V*F = p.base + p.slope D * V * F

lemma transport_nn (p : Setup l τ k) : 0 ≤ p.transport :=
  div_nonneg (cost_pos l p.p₂ p.p₃).le
    (sub_nonneg.mpr (show (1:ℝ) ≤ l.val by exact_mod_cast l.property))

lemma small_range (p : Setup l τ k) (pr : Forest.Prices p.c₀ D) (r : 0 < d) :
    ∃ V : ℝ, 0 < V ∧ ∀ v : ℝ, 0 ≤ v → v ≤ V →
      (p.transport+p.slope D)*v + d/4 ≤ d/2 ∧ 14*p.transport*v ≤ d/16 ∧ p.rate D * v ≤ d/32 := by
  let H := 1 + 15*p.transport + p.slope D
  have h := transport_nn p
  have g := slope_nn pr
  have y : 0 < H := by unfold H; positivity
  refine ⟨d/32/H,by positivity,?_⟩
  intro v t w
  have b := (le_div_iff₀' y).mp w
  unfold H at b
  unfold Setup.rate
  refine ⟨?_,?_,?_⟩ <;> linarith only [b,r,t,mul_nonneg h t,mul_nonneg g t]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
