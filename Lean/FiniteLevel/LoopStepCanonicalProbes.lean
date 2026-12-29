import LoopStepCanonicalLimit
/-!
# All bounded measurable probes and normalized pointwise representatives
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

def Region (V : ℝ) (M : Shape) (L B : ℝ) :=
  {x : ℝ × Field M | x.1 ∈ Set.Icc L B ∧ Inside V M x.1}

namespace VolumeBands
variable (g : VolumeBands l τ k V)
include g

theorem representative (s : Inside V M F) :
    (⇑(observedLimit l τ k M F)) =ᵐ[prior M] limitValue l τ k M F := by
  rw [← g.consistent s]
  exact ((fromDensity (observedLimit l τ k (Cells.fine l M) (l.val*F))).out
    (Cut.whole l M) (le_max_right (F/τ) 0)).ia.coeFn_toL1

theorem values (s : Inside V M F) (U : Field M) :
    limitValue l τ k M F U = (Cut.whole l M).applyK (max (F/τ) 0)
      (limitValue l τ k (Cells.fine l M) (l.val*F)) U := by
  rw [limitValue,Cut.applyK,Cut.applyK]
  apply integral_congr_ae
  filter_upwards [g.representative (s.scale l)] with W w
  rw [w]

theorem probes (s : Inside V M F) {f : Field M → ℂ}
    (m : Measurable f) {C : ℝ} (b : ∀ U, ‖f U‖ ≤ C) :
    Tendsto (fun n => (observed l τ k n F M).normalizedProbe f) atTop
      (𝓝 (∫ U, f U * limitValue l τ k M F U ∂prior M)) := by
  have e : (∫ U, f U * limitValue l τ k M F U ∂prior M) =
      ∫ U, f U * observedLimit l τ k M F U ∂prior M := by
    apply integral_congr_ae
    filter_upwards [g.representative s] with U h
    rw [h]
  rw [e]
  exact observed_probe (g.at_mesh s) m b

theorem normalized (s : Inside V M F) :
    (∫ U, limitValue l τ k M F U ∂prior M) = 1 := by
  have w := g.probes s (measurable_const (a := (1:ℂ))) (C := 1) (fun _ => norm_one.le)
  simp only [one_mul] at w
  apply tendsto_nhds_unique w
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have h := norm_pos_iff.mp (observed_mass l τ k n M s.1)
  simp only [Laws.normalizedProbe,Laws.probe,one_mul]
  exact (div_self h).symm

end VolumeBands
end Canonical

end Step

#print axioms Step.Canonical.VolumeBands.representative
#print axioms Step.Canonical.VolumeBands.values
#print axioms Step.Canonical.VolumeBands.probes
#print axioms Step.Canonical.VolumeBands.normalized

end YMCS.Torus.WilsonLoop.Time
