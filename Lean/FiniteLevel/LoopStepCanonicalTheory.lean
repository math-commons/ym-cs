import LoopStepCanonicalJoint
/-!
# The strengthened fixed-observation theorem with a volume-only hypothesis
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

/-- Absolute volume alone controls this window. In particular, for a
fixed allowed physical volume no positive lower aspect is needed. -/
def Family (l : ℕ+) (τ : ℝ) (k : ℤ) (V : ℝ) : Prop :=
  ∀ M : Shape,
  (∀ L B : ℝ, 0 < L → 0 < B →
    TendstoUniformlyOn (fun n F => observedDensity l τ k n F M)
      (observedLimit l τ k M) atTop {F | F ∈ Set.Icc L B ∧ Inside V M F} ∧
    TendstoUniformlyOn (fun n x => observedValue l τ k n M x.1 x.2)
      (fun x => limitValue l τ k M x.1 x.2) atTop (Region V M L B) ∧
    ContinuousOn (fun x => limitValue l τ k M x.1 x.2) (Region V M L B)) ∧
  ∀ F : ℝ, 0 < F → Forest.count M ≤ V*F^3 →
    (∫ U, limitValue l τ k M F U ∂prior M) = 1 ∧
    (∀ U, limitValue l τ k M F U = (Cut.whole l M).applyK (max (F/τ) 0)
      (limitValue l τ k (Cells.fine l M) (l.val*F)) U) ∧
    ∀ f : Field M → ℂ, Measurable f → (∃ C : ℝ, ∀ U, ‖f U‖ ≤ C) →
      Tendsto (fun n => (observed l τ k n F M).normalizedProbe f) atTop
        (𝓝 (∫ U, f U * limitValue l τ k M F U ∂prior M))

theorem VolumeBands.family (g : VolumeBands l τ k V) : Family l τ k V := by
  intro M
  refine ⟨fun _ _ u w => ⟨g.uniform u w M,g.output u w M,g.joint u w M⟩,?_⟩
  intro F p h
  have s : Inside V M F := ⟨p,h⟩
  refine ⟨g.normalized s,g.values s,?_⟩
  rintro f m ⟨C,b⟩
  exact g.probes s m b

theorem volume_observation (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ V : ℝ, 0 < V ∧ Family l τ k V := by
  obtain ⟨L,r⟩ := actual ht
  refine ⟨L,?_⟩
  intro l o h u k
  obtain ⟨V,p,g⟩ := r l o h u k
  exact ⟨V,p,g.family⟩

end Canonical

end Step

#print axioms Step.Canonical.VolumeBands.family
#print axioms Step.Canonical.volume_observation

end YMCS.Torus.WilsonLoop.Time
