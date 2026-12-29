import TrialMinimum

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


variable (p : 0 < ρ) (a : 0 < η) (b : 0 < β)
    (model : TrialIdentity B P U ρ η) (linkage : LocalScore W P)


lemma selected_local :
    ∀ᶠ w in 𝓝 (0:Space M),
      IsLocalMin (fun y => testCost l M β τ A (w,y)) (selected B w) := by
  have t := (tendsto_id (x := 𝓝 (0:Space M))).prodMk_nhds (selected_limit B)
  filter_upwards [t.eventually (competitors B),selected_value B] with w h e
  exact h.mono fun _ z => e.le.trans z

include p a model
theorem trial_min (b : 0 < β) :
    ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ),
    ∀ i, ∀ d, HasDerivAt (fun t => combinedAt P U u (bump (displacement B ρ η u) i t))
      d 0 → d = 0 := by
  have q := (tendsto_id (x := 𝓝 (0:AngleSlot M → ℝ))).prodMk_nhds (approaching B ρ η)
  filter_upwards [q.eventually model.eventually_nhds,(small_field ρ).eventually
    (selected_local B)] with v h g
  intro i c d
  let x := displacement B ρ η v
  have y : Tendsto (fun t => (v,bump x i t)) (𝓝 0) (𝓝 (v,x)) := by
    have e : Continuous (bump x i) := continuous_const.add (continuous_id.smul continuous_const)
    have w := e.tendsto 0
    rw [show bump x i 0 = x by simp [bump]] at w
    exact tendsto_const_nhds.prodMk_nhds w
  apply local_zero (fixed_min B v (x := x) b (η := η) (ρ := ρ) (by unfold x; rw [true_field B v p a]; exact g) i)
  exact d.congr_of_eventuallyEq ((y.eventually h).mono fun _ he => he.symm)

theorem recover :
    ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), combinedAt P U u (displacement B ρ η u) =
      (normalized ρ (normalizedAction (β/l.val) B.output) u:ℂ) := by
  have q := (tendsto_id (x := 𝓝 (0:AngleSlot M → ℝ))).prodMk_nhds (approaching B ρ η)
  filter_upwards [q.eventually model,(small_field ρ).eventually (selected_value B)] with v h g
  refine h.trans ?_
  change (trial B ρ η v (displacement B ρ η v):ℂ) = _
  rw [trial,view,true_field B v p a,energy,g,normalized,normalizedAction]
  congr 1
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
