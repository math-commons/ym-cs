import StripCutWordOSLink
/-! The canonical isometry intertwines every time and the full invariant projection. -/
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
open UniformSpace.Completion

def Link.lift (u : Link A B) : Space A →L[ℂ] Space B := u.cont.completion

lemma Link.coe (u : Link A B) (f : Pre A) :
    u.lift (f : Space A) = (u.linear f : Space B) := ContinuousLinearMap.completion_apply_coe _ _

theorem Link.norm_eq (u : Link A B) (f : Space A) : ‖u.lift f‖ = ‖f‖ := by
  induction f using induction_on with
  | hp => exact isClosed_eq u.lift.continuous.norm continuous_norm
  | ih f => rw [u.coe,norm_coe,norm_coe,u.norm]

theorem Link.isometry (u : Link A B) : Isometry u.lift := by
  refine Isometry.of_dist_eq fun f g => ?_
  rw [dist_eq_norm,dist_eq_norm,← map_sub,u.norm_eq]

lemma Link.vector (u : Link A B) (x : Point A) : u.lift (state x) = state (u.point x) := by
  rw [state,state,u.coe,ket,ket,u.single]

lemma Link.intertwine (u : Link A B) (s : ℝ≥0) (f : Space A) :
    u.lift (T s f) = T s (u.lift f) := by
  refine total (P := fun g => u.lift (T s g) = T s (u.lift g))
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun x y a b => by simp only [map_add,a,b])
    (fun b x a => by simp only [map_smul,a]) (fun x => ?_) f
  rw [T_state,u.vector,u.vector,T_state]
  simp only [Link.point,move,add_right_comm x.time (s:ℝ)]

lemma Link.project (u : Link A B) (f : Space A) : u.lift (P f) = P (u.lift f) :=
  tendsto_nhds_unique ((u.lift.continuous.tendsto _).comp (tendsto_P f))
    ((tendsto_P _).congr' (.of_forall fun s => (u.intertwine s f).symm))

theorem Link.boundary (u : Link A B) (i : ℕ) :
    u.lift (origin A i) = T (u.lag i) (origin B (u.index i)) := by
  refine tendsto_nhds_unique ((u.lift.continuous.tendsto _).comp (origin_limit A i))
    ((((T _).continuous.tendsto _).comp (origin_limit B (u.index i))).congr'
      (.of_forall fun n => ?_))
  simp only [Function.comp_apply,T_state,u.vector,Link.point,near,move]

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
