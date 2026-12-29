import RebasedCube
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


variable {u v a : ℝ}

variable {P : Field (fine l M) → ℝ} (B₀ : Branch l M β τ A)
  (eqn : P =ᶠ[𝓝 1] A)
open YMCS.AnalyticHistory
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1)) {G : ScoreRows.Expansion l M}
variable (repr : ScoreRows.Represents β τ P b G) (p : 0 < b) (s : 0 < σ) (d₀ : σ ≤ 1)
    (a₀ : 0 ≤ t) (e : t ≤ 1/2)
    (w : AngleSlot M → ℝ) (hw : ∀ j, |w j| ≤ 1)

variable (small : ImplicitRows.Small loc (rawMark l M) hr (lin B₀ t) (nl H σ G) (extRows M t))
    (costs : Rows loc (rawMark l M) hr (1/2) X)
    (fixed : ImplicitRows.step (lin B₀ t) (nl H σ G) (extRows M t) X = X)


include eqn old ht repr p s d₀ a₀ e small costs fixed in
theorem rebased_chart : ScoreRows.Chart (rebase B₀ eqn) hr σ b t X := by
  refine ⟨costs,fun v hv => rebase_cube B₀ eqn old ht H repr p s d₀ a₀ e v hv small costs fixed,
    fun v hv => rebase_real B₀ eqn old ht H repr p s d₀ a₀ e v hv small costs fixed,?_⟩
  have cg : Tendsto (fun v => (v,selected B₀ v)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (selected_limit B₀)
  have gv : ∀ᶠ v in 𝓝 0, grad l M β τ P (v,selected B₀ v) = 0 := by
    filter_upwards [cg.eventually (grad_germ eqn),grad_vanish B₀ old] with v k e
    exact k.trans e
  have g : Tendsto (fun w => (σ*b*t) • assemble M w) (𝓝 0) (𝓝 0) := by
    simpa using ((assemble M).continuous.tendsto 0).const_smul (σ*b*t)
  filter_upwards [ScoreRows.near B₀ s p t,g.eventually (selected_point B₀),
    g.eventually gv] with v k y f
  intro hv
  rw [map_smul]
  refine ⟨y,?_⟩
  let Y := selected B₀ ((σ*b*t) • assemble M v)
  let x := fun i : Slot l M => (σ*b)⁻¹ * Y i.1 i.2
  have q : 0 < σ*b := by positivity
  have hx (i) : |x i| ≤ 1/2 := by
    rw [show x i = _ from rfl,abs_mul,abs_of_pos (inv_pos.mpr q),inv_mul_le_iff₀ q]
    exact ((PiLp.norm_apply_le _ i.2).trans ((PiLp.norm_apply_le Y i.1).trans k.le)).trans_eq
      (by ring)
  have c : (σ*b) • vector x = Y := smul_inv_smul₀ q.ne' Y
  have f₀ : grad l M β τ P (pair σ b t v x) = 0 := by
    rw [pair,c]
    exact f
  have z := (rebase_cube B₀ eqn old ht H repr p s d₀ a₀ e v hv small costs fixed).2 x hx f₀
  intro i
  rw [recenter,map_smul,← show readRows (unitPoint v hv) X i = evaluate (unitPoint v hv) (X i) from rfl,
    rebase_real B₀ eqn old ht H repr p s d₀ a₀ e v hv small costs fixed,← z,rawComponent,map_smul]
  exact (map_smul (componentCL i.1 i.2) (σ*b) (vector x)).symm.trans (congrArg _ c)

end
end YMCS.Torus.Vacuum.Slice.Continuation
