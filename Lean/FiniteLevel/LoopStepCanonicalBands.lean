import LoopStepCanonicalCost
/-!
# Uniform Cauchy bands with no periodic comparison factor
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving


open YMCS.Torus.ObservationGrid YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Real

variable {l : ℕ+} {τ γ D V a F R : ℝ} {k : ℤ} {M : Shape} {n : ℕ}
    {p : Axial.Setup l τ k} {m H : ℕ} {Q : ℝ} {x y z : ℝ}

/-- Only the physical return price is retained. The shortest length
bounds the stopping threshold but does not multiply the allowed volume. -/
theorem bands {d C b W : ℝ}
    (r : ReturnControl p γ D V d C)
    (inside : Inner p m) (q : 0 < b) (q₂ : 64*b ≤ d)
    (v₁ : W ≤ V) (v₂ : 2* |C| *W ≤ b) (ha : 0 < a)
    (ht : 0 < τ) (tr : Tracing p γ D Q H) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ B : ℝ, BandCauchy l τ k a W ε L B := by
  obtain ⟨A,i,j⟩ := r _ ha
  obtain ⟨L₀,c⟩ := variation ht tr
  have t : Tendsto (fun F : ℝ => exp (-(b*F))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop q))
  have cut : ∀ᶠ F : ℝ in atTop,
      L₀ ≤ F ∧ 0 < F ∧ 5 ≤ b*F ∧ (m:ℝ) ≤ a*F ∧ exp (-(b*F)) ≤ ε := by
    filter_upwards [eventually_ge_atTop L₀,eventually_gt_atTop (0:ℝ),
      higher 5 q,higher m ha,t.eventually (ge_mem_nhds he)] with F u y f e h
    exact ⟨u,y,f,e,h⟩
  obtain ⟨L,r₀⟩ := eventually_atTop.1 ((j.and (due q v₂ i p.base)).and cut)
  filter_upwards [eventually_ge_atTop L] with L' g B M
  obtain ⟨d₀,h⟩ := c B (b*B) M
  refine ⟨d₀,?_⟩
  intro F u y s n j₀ t₁ t₂
  obtain ⟨⟨price,cost⟩,u₀,f,e,z,k⟩ := r₀ F (g.trans u)
  have w : WindowSize a V F M :=
    ⟨s.1,s.2.trans (mul_le_mul_of_nonneg_right v₁ (by positivity))⟩
  have a₀ : SectionOn p M := inside M (fun i => by exact_mod_cast z.trans (s.1 i))
  have paid : exp (-(d/8*F)) ≤ exp (-(8*(b*F))) :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right q₂ f.le])
  obtain ⟨X,hx,cx⟩ := price M w n _ paid (cost _ s.2)
  obtain ⟨Y,hy,cy⟩ := price M w j₀ _ paid (cost _ s.2)
  exact (h F u₀ y n j₀ t₁ t₂ e (mul_le_mul_of_nonneg_left y q.le) hx hy a₀ cx cy).trans k

end Canonical

end Step

#print axioms Step.Canonical.bands

end YMCS.Torus.WilsonLoop.Time
