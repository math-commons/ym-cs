import CloverShellFailRateRare
/-! Uniform in depth and in terminal events satisfying both positive rarity tests. -/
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

theorem return_rare_rows (tr : TrialEquipped p γ D₁ P H₀)
    (s : PressureWindow p (p.dataAt γ D₁) σ T₀) (j₀ : 0 < σ)
    {K₀ : ℝ} {m₀ : ℕ+} (ready : ReadyAlong p (p.dataAt γ D₁) m D C E K₀)
    (hl₀ : 32 ≤ l.val) (ht : 0 < τ) (g : 0 < ρ) (rg : RateRange p m₀ ρ) :
    ∃ V : ℝ, 0 < V ∧ ∀ a, 0 < a → ∀ᶠ F : ℝ in atTop,
    ∀ M, WindowSize a V F M → ∀ n, ∃ J X, Produced p γ D₁ P H₀ n M F J X ∧ Guided p n F J ∧
      Proportional p J (Z (inputGrid l n M) (F*l.val^n) k)
        (exp (Forest.rejectionRate l ρ/16*F)) ∧
      ∃ I, Forest.ForwardHistory l τ p.r₀ p.r₀ k n F (source l k M F n) I J ∧
        ∀ f : Comparison.Test M, f.rare (source l k M F n) I (Forest.rejectionRate l ρ*F) →
          f.variation J ≤ exp (-(Forest.rejectionRate l ρ/8*F)) *
            ‖Z (inputGrid l n M) (F*l.val^n) k‖ := by
  have hl : 2 ≤ l.val := by omega
  have j : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  obtain ⟨V,v,h⟩ := saving hl p ready.1 j
  obtain ⟨B,r⟩ := eventually_atTop.mp (rg.2 _ v)
  refine ⟨V,v,?_⟩
  intro a ha
  obtain ⟨A,b,t⟩ := s.quote j₀ ready hl ha
  have g₁ : 0 < Forest.rejectionRate l ρ/32 := by positivity
  filter_upwards [window_room p ha v,h _ b,t,eventually_ge_atTop p.B,
    eventually_ge_atTop B,higher m₀.val ha,higher 5 g₁,rare_cap hl₀ g V ha rg]
    with F w y q f e tall gg cap M size n
  have a₁ := w M size
  have a₂ := zero_lt_one.trans_le (p.large.trans f)
  have v₁ := (div_le_iff₀ (by positivity : 0 < F^3)).mpr size.2
  obtain ⟨u,r₀⟩ := y _ (div_pos (Forest.count_pos M) (pow_pos a₂ 3)).le v₁
  refine rare_return tr ready.1 hl ht f a₁.1 a₁.2 r₀ ?_ v₁
    (fun _ z => r _ (e.trans z)) gg (cap M size n) (fun o => q size.1 o)
  intro i
  exact_mod_cast tall.trans (size.1 i)




end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

