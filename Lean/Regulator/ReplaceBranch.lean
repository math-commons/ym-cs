import UniformAngleBall
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

variable {B : Branch l M β τ A} {T : Field M → Field (fine l M)}

/-- The compact comparison built into a Branch is local at the identity.
A change of the center away from its germ preserves every competitor test. -/
def replace (e : T =ᶠ[𝓝 1] B.center) : Branch l M β τ A where
  center := T
  smooth V v h := by
    obtain ⟨u,j⟩ := B.smooth V v h
    have a := (identity_limit h).eventually e
    refine ⟨u,fun i => ⟨?_,?_⟩⟩
    · change (T (V 0) i).val = _
      rw [show T (V 0) = B.center (V 0) from a.self_of_nhds]
      exact (j i).1
    intro y z
    refine ((j i).2 y z).congr_of_eventuallyEq ?_
    filter_upwards [a] with t b
    simp only [b]
  tree V v h := by
    filter_upwards [B.tree V v h,(identity_limit h).eventually e] with t a b
    rwa [b]
  compare V v h U w u tr := by
    filter_upwards [B.compare V v h U w u tr,(identity_limit h).eventually e] with t a b
    rwa [b]

theorem same_output (e : T =ᶠ[𝓝 1] B.center) :
    (replace e).output =ᶠ[𝓝 1] B.output := by
  filter_upwards [e] with V v
  exact congrArg (charge _ _ _ _ _ V) v

end
end YMCS.Torus.Vacuum.Slice.Continuation
