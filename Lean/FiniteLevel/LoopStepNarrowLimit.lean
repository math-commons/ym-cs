import LoopStepNarrowSetup
/-!
# Actual identity-normalized limits on an arbitrarily small auxiliary chart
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

open ScoreRows.Propagation.Assembly.Moving.Sequence
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.ClassicalTail
open YMCS.Ward YMCS.Vertices
open Retained
open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {l : ℕ+} {τ L₀ d₁ d₂ : ℝ} {k : ℤ}



open YMCS.SignedCover.TiltDisk

def ProfileLimit (p : Axial.Setup l τ k) (γ D : ℝ) : Prop :=
  ∃ B : ℝ, ∀ F : ℝ, B ≤ F → ∀ M : Shape,
    (∃ J : ℕ → Laws M, ∀ n, ReadAt p γ D M F n (J n)) ∧
    ∀ J : ℕ → Laws M, (∀ n, ReadAt p γ D M F n (J n)) →
      (∀ n, (J n).a 1 ≠ 0) ∧
      ∀ u : AngleBox M p.c, ∃ z : ℂ, z ≠ 0 ∧
        Tendsto (fun n => (J n).a (expPoint p.t u.val) / (J n).a 1) atTop (𝓝 z)

theorem profile {p : Axial.Setup l τ k} {γ D Q : ℝ} {H : ℕ}
    (ht : 0 < τ) (g : Tracing p γ D Q H) : ProfileLimit p γ D := by
  obtain ⟨L,h⟩ := exact_cost ht g (YMCS.Descent.signed_actual ht g)
  obtain ⟨_,_,w⟩ := g.budget
  refine ⟨max L p.B,?_⟩
  intro F u M
  obtain ⟨x,y⟩ := max_le_iff.mp u
  have r (n : ℕ) : ∃ J : Laws M, ReadAt p γ D M F n J := by
    obtain ⟨J,_,d⟩ := produce g.ready y n M
    exact ⟨J,d.read⟩
  refine ⟨Classical.axiomOfChoice r,?_⟩
  intro J q
  have a (n : ℕ) := (q n).anchored w
  refine ⟨fun n => (a n).2.2.1,?_⟩
  intro v
  have c : CauchySeq (fun n => anchoredLog p (J n) v) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨d,b⟩ := h F M _ (half_pos he)
    refine ⟨d,fun n i j z => ?_⟩
    rw [dist_eq_norm]
    exact (b F x le_rfl j n z i (q j) (q n) v).trans_lt (half_lt_self he)
  obtain ⟨z,d⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨Complex.exp z,Complex.exp_ne_zero _,?_⟩
  refine (Complex.continuous_exp.continuousAt.tendsto.comp d).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,(a n).2.2.2 v,mul_div_cancel_left₀ _ (a n).2.2.1]

theorem small_profile (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∀ d₁ d₂ : ℝ, 0 < d₁ → 0 < d₂ →
        ∃ (p : Axial.Setup l τ k) (γ D : ℝ),
          0 < p.ε ∧ p.ε ≤ d₁ ∧ 0 < p.c*p.t ∧ p.c*p.t ≤ d₂ ∧ ProfileLimit p γ D := by
  obtain ⟨L,t⟩ := auxiliary ht
  refine ⟨L,?_⟩
  intro l o h y k e f u v
  obtain ⟨p,γ,D,_,_,z,x,g⟩ := t l o h y k e f u v
  exact ⟨p,γ,D,p.room.scale,z,mul_pos p.room.live p.pos,x,profile ht g⟩

end Canonical

end Step

#print axioms Step.Canonical.profile
#print axioms Step.Canonical.small_profile

end YMCS.Torus.WilsonLoop.Time
