import StripCutWordOSIdentity
/-! A constant unit diagonal gives a unit fixed vector even when the zero-energy subspace is degenerate. -/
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
variable {A : Law}

lemma constant_state {i : ℕ} (e : ∀ t : ℝ, 0 < t → A.data t i i = 1)
    (x : Point A) (l : x.label = i) : ‖state x‖ = 1 ∧ P (state x) = state x := by
  have a := add_pos x.pos x.pos
  have h := state_energy x
  rw [l,e _ a,Complex.one_re] at h
  have j : ‖state x‖ = 1 := by nlinarith only [h,norm_nonneg (state x)]
  obtain ⟨V,v,_⟩ := A.spectral.vacuum
  have d : V i i = 1 :=
    tendsto_nhds_unique (v i i) (tendsto_const_nhds.congr'
      ((eventually_gt_atTop (0:ℝ)).mono fun t p => (e t p).symm))
  have q := center_energy v x 0
  simp only [T_zero,NNReal.coe_zero,add_zero,remainder,Pi.sub_apply,l,e _ a,d,
    sub_self,Complex.zero_re,sq_eq_zero_iff,norm_eq_zero,center,sub_eq_zero] at q
  exact ⟨j,q.symm⟩

theorem constant_origin {i : ℕ} (e : ∀ t : ℝ, 0 < t → A.data t i i = 1) :
    ‖origin A i‖ = 1 ∧ ∀ s, T s (origin A i) = origin A i := by
  have h := origin_limit A i
  have u (n : ℕ) := constant_state e (near A i n) rfl
  exact ⟨tendsto_nhds_unique h.norm (tendsto_const_nhds.congr'
    (.of_forall fun n => (u n).1.symm)),(fixed_iff _).mp
      (tendsto_nhds_unique ((P.continuous.tendsto _).comp h)
        (h.congr' (.of_forall fun n => (u n).2.symm)))⟩

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
