import LoopStepCanonicalLog
import ObservedTheorem
/-!
# Absorbing the variation cost at an arbitrary fixed stopping grid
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

/-- One comparison for the entire band. The cost R at a fixed stop
can be any finite number. There is no relation to the side length. -/
theorem variation (ht : 0 < τ) (g : Tracing p γ D Q H) :
    ∃ L : ℝ, ∀ B R : ℝ, ∀ M : Shape, ∃ d : ℕ,
      ∀ F, L ≤ F → F ≤ B → ∀ n j : ℕ, d ≤ n → d ≤ j →
        ∀ {X Y I J : Laws M} {x : ℝ}, 5 ≤ x → x ≤ R →
          ReadAt p γ D M F n X → ReadAt p γ D M F j Y → SectionOn p M →
          CapBudget I (X.inner p.r₀) x → CapBudget J (Y.inner p.r₀) x →
            ‖unitDensity I - unitDensity J‖ ≤ exp (-x) := by
  obtain ⟨L,h⟩ := exact_cost ht g (YMCS.Descent.signed_actual ht g)
  obtain ⟨_,_,w⟩ := g.budget
  refine ⟨L,?_⟩
  intro B R M
  obtain ⟨d,r⟩ := h B M (exp (-(8*R))) (exp_pos _)
  refine ⟨d,?_⟩
  intro F u y n j v f X Y I J x a b g₁ g₂ s t₁ t₂
  have c : exp (-(8*R)) ≤ exp (-(8*x)) := exp_le_exp.mpr (by linarith only [b])
  have q : exp (-(8*R)) ≤ 1 := exp_le_one_iff.mpr (by linarith only [a,b])
  have e := cap_distance g₁ g₂ (g₁.anchored w) (g₂.anchored w) s
    (r F u y n j v f g₁ g₂) q
  refine t₁.compare t₂ (e.trans ?_) a
  exact mul_le_mul_of_nonneg_right (by linarith only [c,exp_pos (-(8*x))]) (by
    unfold Laws.mass
    exact integral_nonneg (fun _ => norm_nonneg _))

theorem due {b A C : ℝ} (q : 0 < b) (g : 2* |C| *V ≤ b)
    (i : 0 ≤ A) (B : ℝ) :
    ∀ᶠ F in atTop, ∀ M : Shape, Forest.count M ≤ V*F^3 →
      B + A*(Forest.count M/F^3) + C*(Forest.count M/F^3)*F ≤ b*F := by
  filter_upwards [higher (B + A*V) (half_pos q),
    eventually_gt_atTop (0:ℝ)] with F u f M m
  have t := Forest.count_pos M
  have x : 0 ≤ Forest.count M/F^3 := by positivity
  have y := (div_le_iff₀ (by positivity : 0 < F^3)).mpr m
  have j := mul_le_mul_of_nonneg_left y i
  have w := mul_le_mul (le_abs_self C) y x (abs_nonneg C)
  have z : C*(Forest.count M/F^3) ≤ b/2 := by linarith only [w,g]
  linarith only [j,u,mul_le_mul_of_nonneg_right z f.le]

end Canonical

end Step

#print axioms Step.Canonical.variation
#print axioms Step.Canonical.due

end YMCS.Torus.WilsonLoop.Time
