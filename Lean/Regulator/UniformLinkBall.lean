import FirstCommonDisk
import ProjectiveLink
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

lemma inverse_coords (a : Space M) : coord (lift a) = a := by
  ext e i
  exact (YMCS.Ward.Link.extract (a e) 1 i).trans (one_mul _)

lemma raw_coords (x : Space2 l M) : rawCoord l M (rawPoint x) = x := by
  rw [rawPoint,rawCoord,inverse_coords,retract]

lemma norm_small {U : Field M} (p : 0 < r)
    (a : ∀ e, ‖Angular.get (U e)‖ < r) : ‖coord U‖ < r :=
  (pi_norm_lt_iff p).mpr a

open scoped Matrix.Norms.L2Operator
theorem from_link (p : 0 < r) : ∃ q : ℝ, 0 < q ∧
    ∀ {M : Shape} {V : Field M}, Small q V →
      ‖coord V‖ < r ∧ lift (coord V) = V ∧ ContinuousAt coord V := by
  have h : ∀ᶠ u : SU in 𝓝 1, ‖Angular.get u‖ < r ∧
      curve (Angular.get u) 1 = u ∧ (u.val 0 0).re ≠ 0 := by
    have c : Continuous (fun u : SU => (u.val 0 0).re) :=
      Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)
    exact (Angular.get_near.norm.eventually (gt_mem_nhds (by simpa using p))).and
      (Angular.back.and (c.continuousAt.eventually_ne (by simp)))
  obtain ⟨q,o,f⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨q,o,fun {N V} x => ?_⟩
  simp only [Small,deq] at x
  refine ⟨norm_small p (fun e => (f (show V e ∈ Metric.ball 1 q from x e)).1),
    funext (fun e => (f (show V e ∈ Metric.ball 1 q from x e)).2.1),?_⟩
  refine continuousAt_pi.mpr fun e => continuousAt_pi.mpr fun i => ?_
  have c (j) : Continuous (fun U : Field N => (U e).val 0 j) :=
    (continuous_apply e).subtype_val.matrix_elem 0 j
  have z : Continuous (fun U : Field N => (color (U e).val i).re) := by
    unfold color
    split_ifs <;> simp only [Complex.ofReal_re]
    · exact Complex.continuous_im.comp (c 0)
    · exact Complex.continuous_re.comp (c 1)
    · exact Complex.continuous_im.comp (c 1)
  exact (((Complex.continuous_re.comp (c 0)).continuousAt).inv₀
    (f (show V e ∈ Metric.ball 1 q from x e)).2.2).mul z.continuousAt

end
end YMCS.Torus.Vacuum.Slice.Continuation
