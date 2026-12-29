import CenterRayError
set_option autoImplicit false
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}


lemma chart_error (c : ScoreRows.Chart B hr σ b t X)
    (s : ContDiffAt ℝ ω (selected B) 0) (p : 0 < σ*b)
    (hu : ∀ i, |u i| ≤ 1) {v : ℝ} (g : |v| ≤ 1) (i : Slot l M) :
    |σ*b * out X (v • u) i - Slice.response B (assemble M ((σ*b*t) • (v • u))) i.1 i.2|
      ≤ v^2 * (σ*b/2) := by
  let w := (σ*b*t) • u
  let f := fun v : ℝ => rawComponent B i.1 i.2 (v • w)
  let F := recenter X b σ i
  have o : f 0 = 0 := by simp only [f,zero_smul,raw_vanish]
  have a : ∀ᶠ x in 𝓝 0, ray u F x = f x := by
    have h : Tendsto (fun v : ℝ => v • u) (𝓝 0) (𝓝 0) := by
      simpa using (ray_linear u).continuousAt.tendsto
    filter_upwards [h.eventually c.agrees,
      (continuous_abs.tendsto _).eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))] with v a y
    have j := YMCS.Degrees.inside u hu (show |v| < 1 from y).le
    rw [on_ray u F v j,(a j).2 i,smul_comm]
  have h : HasFDerivAt (rawComponent B i.1 i.2) (fderiv ℝ (rawComponent B i.1 i.2) 0)
      ((0:ℝ) • w) := by
    rw [zero_smul]
    exact ((raw_smooth B _ _ s).differentiableAt (by simp)).hasFDerivAt
  have d := h.comp_hasDerivAt 0 (ray_linear w)
  rw [raw_derivative B _ _ s] at d
  have j := linear_error hu d o a g
  have hv := YMCS.Degrees.inside u hu g
  rw [on_ray u F v hv] at j
  have k : ‖F‖ ≤ σ*b/2 := by
    rw [show F = (σ*b) • X i from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact (mul_le_mul_of_nonneg_left ((boundNorm _ _).trans (c.rows i)) p.le).trans_eq (by ring)
  refine le_trans ?_ (j.trans (mul_le_mul_of_nonneg_left k (sq_nonneg v)))
  rw [out,eval_eq _ _ hv,smul_comm (σ*b*t),map_smul,map_smul]
  unfold F recenter
  rw [map_smul (evaluate (unitPoint (v • u) hv)),Complex.real_smul]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact le_rfl

end
end YMCS.Torus.Vacuum.Slice.Continuation
