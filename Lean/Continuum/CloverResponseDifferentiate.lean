import CloverResponseSusceptibility
/-! Heat differentiation inserts total Wilson energy into any fixed continuous mark. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

lemma heat_cont (N : Shape) : Continuous (heatSource (N:=N)) :=
  (Complex.continuous_ofReal.comp energy_continuous).neg

lemma z_ne (N : Shape) (k : ℤ) (h : 0 ≤ β) : Z N β k ≠ 0 :=
  norm_pos_iff.mp (zpos h k N)

theorem derivative_real (k : ℤ) (b : Continuous f) (p : 0 ≤ β) :
    HasDerivAt (fun x => (expectation x k f).re) (pair β k f heatSource).re β := by
  have w : HasDerivAt (perturbed β k f heatSource) (pair β k f heatSource) ((↑(β-β:ℝ)):ℂ) := by
    rw [sub_self,Complex.ofReal_zero]
    exact tilt_slope (z_ne N k p) b (heat_cont N)
  have e := w.real_of_complex.comp (h:=fun x => x - β) β ((hasDerivAt_id' β).sub_const β)
  simpa only [Function.comp_def,driven,show ∀ x : ℝ, β + (x - β) = x from fun x => by ring,mul_one] using e

def variance (N : Shape) (k : ℤ) (β : ℝ) :=
  (pair (N:=N) β k heatSource heatSource).re

theorem slope_deriv (N : Shape) (k : ℤ) (p : 0 ≤ β) :
    HasDerivAt (slope N k) (variance N k β) β := derivative_real k (heat_cont N) p

lemma variance_twin (N : Shape) (k : ℤ) (p : 0 ≤ β) :
    variance N k β = (twin (N:=N) β k heatSource heatSource).re / 2 := by
  rw [twin_identity (z_ne N k p) (heat_cont N) (heat_cont N)]
  simp [variance,Complex.mul_re]

end YMCS.Marked.Replicas
end
