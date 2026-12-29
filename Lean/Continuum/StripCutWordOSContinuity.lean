import StripCutWordOSTransfer
/-! Continuity of a translated kernel vector follows from its diagonal Laplace law alone. -/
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

lemma diagonal_continuous (A : Law) (i : ℕ) (b : ℝ≥0 → ℝ) (c : Continuous b)
    (p : ∀ t, 0 < b t) : Continuous (fun t => (A.data (b t) i i).re) := by
  obtain ⟨ρ,l,u⟩ := diagonal_law A i
  simp_rw [fun t => u (b t) (p t)]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  unfold ContinuousAt transform
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
  · exact .of_forall fun _ => by fun_prop
  · exact .of_forall fun t => l.domination (p t).le
  · exact integrable_const _
  exact .of_forall fun x => (show Continuous (fun s => exp (-b s*x)) by fun_prop).continuousAt

lemma state_energy (x : Point A) : ‖state x‖^2 = (A.data (x.time+x.time) x.label x.label).re := by
  rw [state,norm_coe,energy]

lemma state_distance (x : Point A) (t : ℝ≥0) :
    Continuous (fun s : ℝ≥0 => ‖T s (state x) - T t (state x)‖^2) := by
  simp_rw [T_state,norm_sub_sq (𝕜 := ℂ),state_energy,correlation]
  have p := fun s => (move s x).pos
  have m : Continuous fun s => (move s x).time := by simp only [move]; fun_prop
  exact ((diagonal_continuous A x.label _ (m.add m) (fun s => add_pos (p s) (p s))).sub
    (continuous_const.mul (diagonal_continuous A x.label _ (m.add continuous_const)
      (fun s => add_pos (p s) (p t))))).add continuous_const

theorem state_continuous (x : Point A) : Continuous (fun s => T s (state x)) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h := ((state_distance x t).sqrt).tendsto t
  simpa only [dist_eq_norm,sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_zero] using h

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
