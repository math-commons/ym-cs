import ProjectiveDomain
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open scoped Matrix.Norms.L2Operator
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {U : E → Field M}
theorem field_cont (a : FieldAt U x) : ContinuousAt U x := by
  rw [ContinuousAt,tendsto_pi_nhds]
  intro e
  rw [tendsto_subtype_rng]
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (a e i j).continuousAt.tendsto

theorem inside (p : 0 < r) (a : FieldAt U x) (d : Small r (U x)) :
    ∀ᶠ y in 𝓝 x, Small r (U y) := by
  have h : ContinuousAt (fun y => dist (U y) 1) x := (field_cont a).dist continuousAt_const
  exact (h.tendsto.eventually (gt_mem_nhds ((small_iff p).mp d))).mono
    fun _ e => (small_iff p).mpr e

end
end YMCS.Torus.Vacuum.Slice.Continuation
