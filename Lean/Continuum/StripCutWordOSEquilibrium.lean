import StripCutWordOSCauchy
/-! The strong limit is an orthogonal projection onto all time-invariant states. -/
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

def equilibrium (f : Space A) := (equilibrate f).choose

lemma tendsto_equilibrium (f : Space A) :
    Tendsto (fun s => T s f) atTop (𝓝 (equilibrium f)) := (equilibrate f).choose_spec

def equilibriumLinear : Space A →ₗ[ℂ] Space A where
  toFun := equilibrium
  map_add' f g := tendsto_nhds_unique (tendsto_equilibrium _) (by
    simpa only [map_add] using (tendsto_equilibrium f).add (tendsto_equilibrium g))
  map_smul' b f := tendsto_nhds_unique (tendsto_equilibrium _) (by
    simpa only [map_smul,RingHom.id_apply] using (tendsto_equilibrium f).const_smul b)

def P : Space A →L[ℂ] Space A :=
  equilibriumLinear.mkContinuous 1 fun f => by
    rw [one_mul]
    exact le_of_tendsto (tendsto_equilibrium f).norm (.of_forall fun t => T_contract t f)

theorem tendsto_P (f : Space A) : Tendsto (fun s => T s f) atTop (𝓝 (P f)) :=
  tendsto_equilibrium f

lemma T_P (s : ℝ≥0) (f : Space A) : T s (P f) = P f := by
  have q : Tendsto (fun t => s+t) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_self) tendsto_id
  exact tendsto_nhds_unique (((T s).continuous.tendsto _).comp (tendsto_P f))
    (((tendsto_P f).comp q).congr' (.of_forall fun t => T_add s t f))

theorem fixed_iff (f : Space A) : P f = f ↔ ∀ s, T s f = f := by
  refine ⟨fun e s => by rw [← e,T_P],fun h => ?_⟩
  exact tendsto_nhds_unique (tendsto_P f) (by simp only [h]; exact tendsto_const_nhds)

lemma P_P (f : Space A) : P (P f) = P f := (fixed_iff _).mpr fun s => T_P s f

theorem P_symmetric (f g : Space A) : ⟪P f,g⟫_ℂ = ⟪f,P g⟫_ℂ :=
  tendsto_nhds_unique ((tendsto_P f).inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner (tendsto_P g)).congr' (.of_forall fun s => (T_symmetric s f g).symm))

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
