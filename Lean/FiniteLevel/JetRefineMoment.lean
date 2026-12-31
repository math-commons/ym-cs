import JetRefineAverage
import JetRefineIntegral
/-!
# Gaussian averages and centered pairings with propagated probes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)

def estimatedMean (f : s.InputField) (m : ℕ) :=
  Probe.avg (v.law 1) (v.bondProbe f m)

def estimatedPair (j : Fin 2) (f : s.InputField) (m : ℕ) :=
  Probe.cross (v.law 2) (v.markQuad j) (v.markProbe f m)

variable {m : ℕ} {C : ℝ} {g : s.InputField}

theorem estimate_mean (b : 1 ≤ s.β)
    (e : s.Near (a.field 0) g (C / s.β^(4*m))) :
    |v.carryBase.im - v.estimatedMean g m| ≤ (a.w 0 + 2*C) / s.β^(2*m) := by
  letI := v.prob 1
  rw [v.carry_eq]
  exact Probe.mean_error _ v.bond_integrable (v.bond_probe b e)

theorem estimate_right (b : 1 ≤ s.β)
    (e : s.Near (s.φ 1) g (C / s.β^(4*m))) :
    |v.directBase.im - v.estimatedPair 0 g m| ≤ 2*s.w 0*((s.w 1 + 2*C) / s.β^(2*m)) := by
  letI := v.prob 2
  rw [v.direct_eq]
  exact Probe.covariance_error _ (v.mark_integrable 0) (v.mark_bound 0)
    (v.mark_integrable 1) (v.mark_probe 1 b e)

theorem estimate_left (b : 1 ≤ s.β)
    (e : s.Near (s.φ 0) g (C / s.β^(4*m))) :
    |v.directBase.im - v.estimatedPair 1 g m| ≤ 2*s.w 1*((s.w 0 + 2*C) / s.β^(2*m)) := by
  letI := v.prob 2
  have u : v.directBase = YMCS.Curvature.Jet.covariance (v.law 2) (v.markQuad 1) (v.markQuad 0) := by
    rw [v.direct_eq,YMCS.Curvature.Jet.covariance,YMCS.Curvature.Jet.covariance,
      mul_comm (∫ X, v.markQuad 0 X ∂v.law 2)]
    simp_rw [mul_comm (v.markQuad 0 _)]
  rw [u]
  exact Probe.covariance_error _ (v.mark_integrable 1) (v.mark_bound 1)
    (v.mark_integrable 0) (v.mark_probe 0 b e)

#print axioms estimate_mean
#print axioms estimate_right
#print axioms estimate_left
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
