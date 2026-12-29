import CloverResponseCurvature
/-! Continuity of the signed curvature at each cutoff. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

lemma avg_cont (k : ℤ) (b : Continuous f) (p : 0 ≤ β) :
    ContinuousAt (fun x => expectation x k f) β := by
  have d := (tilt_slope (z_ne N k p) b (heat_cont N)).continuousAt
  have t : Tendsto (fun x : ℝ => ((x-β:ℝ):ℂ)) (𝓝 β) (𝓝 0) := by
    have q : Continuous (fun x : ℝ => ((x-β:ℝ):ℂ)) := by fun_prop
    simpa using q.continuousAt (x:=β) |>.tendsto
  have e : perturbed β k f heatSource 0 = expectation β k f := by
    simpa using driven β k f 0
  have j := d.tendsto.comp t
  rw [e] at j
  exact j.congr fun x => by simp only [Function.comp_apply,driven,show β + (x-β) = x by ring]

lemma var_cont (N : Shape) (k : ℤ) (p : 0 ≤ β) :
    ContinuousAt (variance N k) β := by
  have u := avg_cont k (heat_cont N) p
  have e := avg_cont (f:=fun U : Field N => heatSource U * heatSource U) k
    ((heat_cont N).mul (heat_cont N)) p
  exact Complex.continuous_re.continuousAt.comp (e.sub (u.mul u))

theorem bend_cont (r : Mesh 1) (k : ℤ) (p : 0 < t) :
    ContinuousAt (bend r k) t := by
  have v (N : Shape) : ContinuousAt (fun u => variance N k (beta 1 r.a * u)) t :=
    (var_cont N k (mul_pos (beta_pos r) p).le).comp (continuousAt_const.mul continuousAt_id)
  exact continuousAt_const.mul ((v _).sub (continuousAt_const.mul (v _)))

end YMCS.Marked.Replicas
end
