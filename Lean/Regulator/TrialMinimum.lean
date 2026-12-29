import BaseScore

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)



def trial (ρ η : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  (ρ^2)⁻¹ * energy l M β τ A (view B ρ η u x)

def TrialIdentity (ρ η : ℝ) :=
  ∀ᶠ z in 𝓝 (0 : (AngleSlot M → ℝ) × (Slot l M → ℝ)),
    combinedAt P U z.1 z.2 = (trial B ρ η z.1 z.2 : ℂ)

def displacement (ρ η : ℝ) (u : AngleSlot M → ℝ) (i : Slot l M) :=
  (η*ρ)⁻¹ * (selected B (atField ρ u) - response B (atField ρ u)) i.1 i.2

lemma true_field (p : 0 < ρ) (a : 0 < η) :
    highField B η ρ u (displacement B ρ η u) = selected B (atField ρ u) := by
  have e : vector (displacement B ρ η u) = (η*ρ)⁻¹ •
      (selected B (atField ρ u) - response B (atField ρ u)) := rfl
  rw [highField,e,smul_inv_smul₀ (by positivity),add_sub_cancel]

lemma approaching (ρ η : ℝ) :
    Tendsto (displacement B ρ η) (𝓝 0) (𝓝 0) := by
  have h := (response B).continuous.tendsto 0
  rw [map_zero] at h
  have y := ((selected_limit B).sub h).comp (small_field ρ)
  rw [sub_zero] at y
  refine tendsto_pi_nhds.mpr fun i => ?_
  have z := ((componentCL i.1 i.2).continuous.tendsto 0)
  rw [map_zero] at z
  have t := ((Complex.continuous_re.tendsto _).comp (z.comp y)).const_mul (η*ρ)⁻¹
  rw [Complex.zero_re,mul_zero] at t
  exact t

lemma fixed_min {x : Slot l M → ℝ} (p : 0 < β)
    (m : IsLocalMin (fun y => testCost l M β τ A (atField ρ u,y)) (highField B η ρ u x))
    (i : Slot l M) : IsLocalMin (fun t => trial B ρ η u (bump x i t)) 0 := by
  have g : Continuous (fun t => vector (bump x i t)) := by
    let c : (Slot l M → ℝ) →L[ℝ] Space2 l M :=
      LinearMap.toContinuousLinearMap {
        toFun := vector
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact c.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h : Continuous (fun t => highField B η ρ u (bump x i t)) :=
    continuous_const.add ((continuous_const (y := η*ρ)).smul g)
  have z : bump x i 0 = x := by simp [bump]
  have k := h.tendsto 0
  rw [z] at k
  filter_upwards [k.eventually m] with t ht
  simp only [trial,view,energy,z]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
