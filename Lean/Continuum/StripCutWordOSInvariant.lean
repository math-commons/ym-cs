import StripCutWordOSOnto
/-! Unitary comparison transports the gap and nontriviality. An inclusion alone pulls back the upper bound and pushes forward excitation. -/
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
variable {m : ℝ}

lemma Link.centered (u : Link A B) (f : Space A) :
    center (u.lift f) = u.lift (center f) := by
  rw [center,center,map_sub,u.project]

theorem Link.pull_gap (u : Link A B) (q : Gap B m) : Gap A m := by
  intro s f
  have h := q s (u.lift f)
  rwa [u.centered,← u.intertwine,u.norm_eq,u.norm_eq] at h

theorem Link.push_excited (u : Link A B) (q : Excited A) : Excited B := by
  obtain ⟨f,p,r⟩ := q
  exact ⟨u.lift f,by rw [← u.project,p,map_zero],by rwa [u.norm_eq]⟩

theorem Link.gap (u : Link A B) (p : Function.Surjective u.index) :
    Gap A m ↔ Gap B m := by
  refine ⟨fun q s f => ?_,u.pull_gap⟩
  obtain ⟨g,rfl⟩ := u.onto p f
  rw [u.centered,← u.intertwine,u.norm_eq,u.norm_eq]
  exact q s g

theorem Link.excited (u : Link A B) (p : Function.Surjective u.index) :
    Excited A ↔ Excited B := by
  refine ⟨u.push_excited,?_⟩
  rintro ⟨f,h,r⟩
  obtain ⟨g,rfl⟩ := u.onto p f
  rw [u.norm_eq] at r
  exact ⟨g,u.isometry.injective (by rw [u.project,h,map_zero]),r⟩

def Link.unitary (u : Link A B) (p : Function.Surjective u.index) : Space A ≃ₗᵢ[ℂ] Space B :=
  { LinearEquiv.ofBijective u.lift.toLinearMap ⟨u.isometry.injective,u.onto p⟩ with
    norm_map' := u.norm_eq }

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
