import StripCutWordOSContract
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.InnerProductSpace.Positive
/-! A self-adjoint positive contraction at every nonnegative real time, on the separated Hilbert space. -/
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
open UniformSpace.Completion

def T (s : ℝ≥0) : Space A →L[ℂ] Space A := (boundedShift s).completion

lemma T_coe (s : ℝ≥0) (f : Pre A) : T s (f : Space A) = (shift s f : Space A) :=
  ContinuousLinearMap.completion_apply_coe _ _

lemma T_state (s : ℝ≥0) (x : Point A) : T s (state x) = state (move s x) := by
  rw [state,T_coe,shift_ket,state]

lemma T_zero (f : Space A) : T 0 f = f := by
  induction f using induction_on with
  | hp => exact isClosed_eq (T 0).continuous continuous_id
  | ih f => rw [T_coe,shift_zero]

lemma T_add (s t : ℝ≥0) (f : Space A) : T (s+t) f = T s (T t f) := by
  induction f using induction_on with
  | hp => exact isClosed_eq (T _).continuous ((T _).continuous.comp (T _).continuous)
  | ih f => rw [T_coe,T_coe,T_coe,shift_add]

theorem T_contract (s : ℝ≥0) (f : Space A) : ‖T s f‖ ≤ ‖f‖ := by
  induction f using induction_on with
  | hp => exact isClosed_le (T _).continuous.norm continuous_norm
  | ih f => rw [T_coe,norm_coe,norm_coe]; exact contraction s f

theorem T_symmetric (s : ℝ≥0) (f g : Space A) : ⟪T s f,g⟫_ℂ = ⟪f,T s g⟫_ℂ := by
  induction f,g using induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f g => rw [T_coe,T_coe,inner_coe,inner_coe,shift_symmetric]

theorem T_positive (A : Law) (s : ℝ≥0) : (T (A := A) s).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨T_symmetric s,fun f => ?_⟩
  rw [← add_halves s,T_add,T_symmetric]
  rw [inner_self_eq_norm_sq_to_K]
  exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (T (s/2) f))) _

theorem T_selfAdjoint (A : Law) (s : ℝ≥0) : IsSelfAdjoint (T (A := A) s) :=
  (T_positive A s).isSelfAdjoint

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
