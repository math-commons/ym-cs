import ChartReadback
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

variable (c : ScoreRows.Chart B hr σ b t X) (p : 0 < σ*b*t)

def choose (X : Slot l M → OutputSeries M) (w t : ℝ) (V : Field M) :=
  rawPoint (continued X w t (Vacuum.coord V))

include c p in
theorem chart_agrees : choose X (σ*b) t =ᶠ[𝓝 1] B.center := by
  have z : divide (σ*b*t) (0:Space M) = 0 := by ext; simp [divide,unpack]
  have u := (divide_regular (σ*b*t) (0:Space M)).continuousAt.tendsto
  rw [z] at u
  filter_upwards [(u.comp cont_coord).eventually c.agrees,
    domain_around p] with V h g
  let v := divide (σ*b*t) (Vacuum.coord V)
  have j (i) : |v i| ≤ 1 := (norm_le_pi_norm _ i).trans (divide_small p g.1).le
  have eq : assemble M ((σ*b*t) • v) = Vacuum.coord V := divide_read p _
  have d := h j
  change rawPoint (selected B (assemble M ((σ*b*t) • v))) =
    B.center (lift (assemble M ((σ*b*t) • v))) ∧ _ at d
  have t₀ : lift (assemble M ((σ*b*t) • v)) = V := by rw [eq,g.2]
  rw [t₀] at d
  rw [← d.1,choose]
  congr 1
  ext i k
  have t₁ := d.2 (i,k)
  rw [recenter,map_smul] at t₁
  have jj := c.real v j (i,k)
  change evaluate _ (X (i,k)) = _ at jj
  change (σ*b) • evaluate (unitPoint v j) (X (i,k)) = rawComponent B i k ((σ*b*t) • v) at t₁
  rw [jj,Complex.real_smul,← Complex.ofReal_mul] at t₁
  change σ*b * out X v (i,k) = _
  rw [out_eq _ j]
  exact Complex.ofReal_injective t₁

end
end YMCS.Torus.Vacuum.Slice.Continuation
