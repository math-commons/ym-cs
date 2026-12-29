import OnCube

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

variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1))

variable {b : ℝ} {G : Expansion l M}

variable (repr : Represents β τ A b G) (p : 0 < b) (s : 0 < σ) (d : σ ≤ 1)
    (a : 0 ≤ t) (e : t ≤ 1/2)
    (u : AngleSlot M → ℝ) (hu : ∀ j, |u j| ≤ 1)

variable (small : ImplicitRows.Small loc (rawMark l M) hr (lin B t) (nl H σ G) (extRows M t))
  {X : Slot l M → OutputSeries M} (costs : Rows loc (rawMark l M) hr (1/2) X)
  (fixed : ImplicitRows.step (lin B t) (nl H σ G) (extRows M t) X = X)


def recenter (X : Slot l M → OutputSeries M) (b σ : ℝ) (i : Slot l M) := (σ*b) • X i

lemma near (s : 0 < σ) (p : 0 < b) (t : ℝ) :
    ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ),
    ‖selected B ((σ*b*t) • assemble M u)‖ < σ*b/2 := by
  have a : Tendsto (fun u => (σ*b*t) • assemble M u) (𝓝 0) (𝓝 0) := by
    simpa using ((assemble M).continuous.tendsto 0).const_smul (σ*b*t)
  exact ((selected_limit B).comp a).norm.eventually
    (gt_mem_nhds (by rw [norm_zero]; positivity))

include old ht repr p s d a e small costs fixed
theorem germ :
    ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), ∀ hu : ∀ j, |u j| ≤ 1,
      rawPoint (selected B (assemble M ((σ*b*t) • u))) =
        B.center (lift (assemble M ((σ*b*t) • u))) ∧
      ∀ i, evaluate (unitPoint u hu) (recenter X b σ i) =
        rawComponent B i.1 i.2 ((σ*b*t) • u) := by
  have g : Tendsto (fun u => (σ*b*t) • assemble M u) (𝓝 0) (𝓝 0) := by
    simpa using ((assemble M).continuous.tendsto 0).const_smul (σ*b*t)
  filter_upwards [near B s p t,g.eventually (selected_point B),
    g.eventually (grad_vanish B old)] with v k y f
  intro hv
  rw [map_smul]
  refine ⟨y,?_⟩
  let Y := selected B ((σ*b*t) • assemble M v)
  let x := fun i : Slot l M => (σ*b)⁻¹ * Y i.1 i.2
  have q : 0 < σ*b := by positivity
  have hx (i) : |x i| ≤ 1/2 := by
    rw [show x i = _ from rfl,abs_mul,abs_of_pos (inv_pos.mpr q),inv_mul_le_iff₀ q]
    exact ((PiLp.norm_apply_le _ i.2).trans ((PiLp.norm_apply_le Y i.1).trans k.le)).trans_eq
      (by ring)
  have c : (σ*b) • vector x = Y := smul_inv_smul₀ q.ne' Y
  have f₀ : grad l M β τ A (pair σ b t v x) = 0 := by
    rw [pair,c]
    exact f
  have z := (on_cube hr B old ht H repr p s d a e v hv small costs fixed).2 x hx f₀
  intro i
  rw [recenter,map_smul,← show readRows (unitPoint v hv) X i = evaluate (unitPoint v hv) (X i) from rfl,
    real_value hr B old ht H repr p s d a e v hv small costs fixed,← z,rawComponent,map_smul]
  exact (map_smul (componentCL i.1 i.2) (σ*b) (vector x)).symm.trans (congrArg _ c)


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
