import StripCutWordOSEquilibrium
/-! Centering removes the entire fixed space, without a rank-one hypothesis. -/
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

def center (f : Space A) := f - P f

lemma P_center (f : Space A) : P (center f) = 0 := by
  rw [center,map_sub,P_P,sub_self]

lemma center_inner (f g : Space A) :
    ⟪center f,center g⟫_ℂ = ⟪f,g⟫_ℂ - ⟪P f,g⟫_ℂ := by
  rw [center,center,inner_sub_right,← P_symmetric,map_sub,P_P,sub_self,
    inner_zero_left,sub_zero,inner_sub_left]

lemma P_T (s : ℝ≥0) (f : Space A) : P (T s f) = P f := by
  have q : Tendsto (fun t => t+s) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_self_add) tendsto_id
  exact tendsto_nhds_unique (tendsto_P _) (((tendsto_P f).comp q).congr'
    (.of_forall fun t => T_add t s f))

lemma T_center (s : ℝ≥0) (f : Space A) : T s (center f) = center (T s f) := by
  rw [center,center,map_sub,T_P,P_T]

theorem vacuum_entry {V : Mixed.Table} (p : AtInfinity A.data V) (x y : Point A) :
    ⟪P (state x),state y⟫_ℂ = V x.label y.label := by
  have a : Tendsto (fun s : ℝ≥0 => x.time+s+y.time) atTop atTop := by
    have y₀ : Tendsto (fun s : ℝ≥0 => (s:ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    refine tendsto_atTop_mono ?_ y₀
    intro s
    change (s : ℝ) ≤ x.time + s + y.time
    linarith only [x.pos,y.pos]
  refine tendsto_nhds_unique ((tendsto_P (state x)).inner tendsto_const_nhds)
    (((p _ _).comp a).congr' (.of_forall fun s => ?_))
  simp only [Function.comp_apply,T_state,correlation,move]

theorem center_energy {V : Mixed.Table} (p : AtInfinity A.data V)
    (x : Point A) (s : ℝ≥0) :
    ‖T s (center (state x))‖^2 =
      (remainder A.data V (x.time+x.time+((s:ℝ)+s)) x.label x.label).re := by
  rw [T_center,T_state,← inner_self_eq_norm_sq (𝕜 := ℂ),center_inner,
    correlation,vacuum_entry p]
  simp only [move,show x.time+(s:ℝ)+(x.time+s) = x.time+x.time+((s:ℝ)+s) by ring]
  rfl

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
