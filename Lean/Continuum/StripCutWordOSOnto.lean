import StripCutWordOSEmbedding
import StripCutWordOSFaithful
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
/-! Shifting each generator by its own finite amount leaves the whole space unchanged when all labels occur. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A B : Law}

theorem rewind {M : Submodule ℂ (Space A)} (c : IsClosed (M : Set (Space A)))
    (h : ∀ s f, f ∈ M → T s f ∈ M) {s : ℝ≥0} {f : Space A} (e : T s f ∈ M) :
    f ∈ M := by
  haveI : CompleteSpace M := c.completeSpace_coe
  obtain ⟨a,p,b,q,rfl⟩ := M.exists_add_mem_mem_orthogonal f
  have r : T s b ∈ M := by
    rw [map_add] at e
    simpa using M.sub_mem e (h s a p)
  have d := (M.mem_orthogonal _).mp q _ r
  rw [← add_halves s,T_add,T_symmetric,inner_self_eq_zero] at d
  rw [T_zero_only _ _ d,add_zero]
  exact p

theorem Link.onto (u : Link A B) (p : Function.Surjective u.index) :
    Function.Surjective u.lift := by
  let M : Submodule ℂ (Space B) := LinearMap.range u.lift.toLinearMap
  have c : IsClosed (M : Set (Space B)) := u.isometry.isClosedEmbedding.isClosed_range
  have h (s : ℝ≥0) (f : Space B) (v : f ∈ M) : T s f ∈ M := by
    obtain ⟨x,rfl⟩ := v
    exact ⟨T s x,u.intertwine s x⟩
  intro f
  refine cyclic (P := fun x => x ∈ M) c M.zero_mem (fun _ _ => M.add_mem)
    (fun b _ => M.smul_mem b) (fun i s => h s _ ?_) f
  obtain ⟨j,rfl⟩ := p i
  exact rewind c h (s := u.lag j) ⟨origin A j,u.boundary j⟩

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
