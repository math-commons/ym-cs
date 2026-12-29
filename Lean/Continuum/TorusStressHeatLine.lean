import SignedFiveClosure
import CloverResponseSmear
import TorusMarkIdentity
import LevelAnalytic
import Mathlib.Analysis.Complex.RealDeriv
/-! The logarithm of a strictly positive heat trace is differentiable at every positive time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}


lemma heat_line {X : ℕ → ℝ} (h : HeatList f X) (p : 0 < t) :
    DifferentiableAt ℝ f t := by
  have r : (t:ℂ) ∈ rightPlane := p
  have d := (h.analytic _ r).differentiableAt.hasDerivAt.real_of_complex
  have v : (continuation X ↑t).re ≠ 0 := by
    rw [h.read p,Complex.ofReal_re]
    exact (Real.exp_pos _).ne'
  refine (d.log v).differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds p] with u i
  rw [h.read i,Complex.ofReal_re,Real.log_exp]

def force (D : Five.Box) (t x y : ℝ) := deriv (fun h => D h x y) t

lemma force_at (w : Five.Trace D) (p : 0 < t) (i : 0 < x) (j : 0 < y) :
    HasDerivAt (fun h => D h x y) (force D t x y) t :=
  (heat_line (w.lists i j).choose_spec p).hasDerivAt

end YMCS.Marked.Stress
end
