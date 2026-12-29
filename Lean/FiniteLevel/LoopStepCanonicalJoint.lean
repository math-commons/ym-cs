import LoopStepCanonicalProbes
/-!
# Uniform output convergence and joint continuity throughout bounded coupling bands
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

namespace VolumeBands
variable (g : VolumeBands l τ k V) {L B : ℝ}
include g

theorem output (u : 0 < L) (w : 0 < B) (M : Shape) :
    TendstoUniformlyOn (fun n x => observedValue l τ k n M x.1 x.2)
      (fun x => limitValue l τ k M x.1 x.2) atTop (Region V M L B) := by
  obtain ⟨C,d⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc L B)
    (output_bound_cont M τ).continuousOn
  have cp : 0 < |C|+1 := by positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have t : 0 < (l.val:ℝ) := by positivity
  obtain ⟨j,h⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp (g.uniform (mul_pos t u) (mul_pos t w) (Cells.fine l M))
      _ (div_pos he cp))
  filter_upwards [eventually_ge_atTop (j+1)] with n hn x s
  cases n with
  | zero => omega
  | succ n =>
    have p := h n (by omega) (l.val*x.1)
      ⟨⟨mul_le_mul_of_nonneg_left s.1.1 t.le,
        mul_le_mul_of_nonneg_left s.1.2 t.le⟩,s.2.scale l⟩
    rw [dist_eq_norm] at p ⊢
    have e : outputBound M τ x.1 ≤ |C|+1 :=
      (le_abs_self _).trans ((d x.1 s.1).trans ((le_abs_self C).trans (by linarith)))
    exact (output_estimate l τ k n M x.1 x.2).trans_lt
      ((mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans_lt ((lt_div_iff₀' cp).mp p))

theorem joint (u : 0 < L) (w : 0 < B) (M : Shape) :
    ContinuousOn (fun x => limitValue l τ k M x.1 x.2) (Region V M L B) := by
  apply (g.output u w M).continuousOn
  apply Eventually.frequently
  filter_upwards with n
  have j : Continuous (fun x : ℝ × Field M => (observed l τ k n x.1 M).trace) :=
    (observed_trace_cont l τ k n M).comp continuous_fst
  exact (j.continuousOn.inv₀ (fun _ hx => norm_pos_iff.mp
      (observed_mass l τ k n M hx.2.1))).mul (observed_continuous l τ k n M).continuousOn

end VolumeBands
end Canonical

end Step

#print axioms Step.Canonical.VolumeBands.output
#print axioms Step.Canonical.VolumeBands.joint

end YMCS.Torus.WilsonLoop.Time
