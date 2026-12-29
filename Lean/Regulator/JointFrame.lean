import FreeDirection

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

open YMCS.SeriesGradient
variable {I : Type} [Fintype I] (L : I → Series (Letter l M)) {ρ : ℝ}
  (u : Letter l M → ℝ) (hu : ∀ j, |u j| ≤ 1)


def Models (ρ : ℝ) (β τ : ℝ) (A : Field (fine l M) → ℝ) :=
  ∀ (v : Letter l M → ℝ) (h : ∀ i, |v i| ≤ 1),
  (∑ j, evaluate (unitPoint v h) (L j)) =
    (energy l M β τ A (ρ • jointCL l M v) : ℂ)

def aim (ρ : ℝ) (u : Letter l M → ℝ) := (ρ/4) • jointCL l M u

def plane (ρ : ℝ) (u : Letter l M → ℝ) (X : Space2 l M) :=
  (1/4:ℝ) • u + ρ⁻¹ • insertCL l M (X - (aim ρ u).2)

lemma origin (ρ : ℝ) : plane ρ u (aim ρ u).2 = (1/4:ℝ) • u := by simp [plane]

lemma plane_deriv (ρ : ℝ) : HasFDerivAt (plane ρ u) (ρ⁻¹ • insertCL l M) (aim ρ u).2 := by
  have d := (hasFDerivAt_id (𝕜 := ℝ) (aim ρ u).2).sub_const (aim ρ u).2
  exact (((insertCL l M).hasFDerivAt.comp _ d).const_smul ρ⁻¹).const_add _

lemma plane_identity (p : 0 < ρ) (X : Space2 l M) :
    ρ • jointCL l M (plane ρ u X) = ((aim ρ u).1,X) := by
  rw [plane,map_add,map_smul,map_smul,smul_add,smul_smul,smul_inv_smul₀ p.ne',
    show ρ*(1/4:ℝ) = ρ/4 by ring,decode]
  change aim ρ u + (0,X-(aim ρ u).2) = _
  ext <;> simp

include hu in
lemma on_plane (a : Models L ρ β τ A) (p : 0 < ρ) :
    (total L ∘ plane ρ u) =ᶠ[𝓝 (aim ρ u).2]
    fun X => Complex.ofReal (energy l M β τ A ((aim ρ u).1,X)) := by
  have t := (plane_deriv u ρ).continuousAt.tendsto
  rw [origin] at t
  filter_upwards [t.eventually (window u hu)] with X hX
  change (∑ j, evaluateReal (L j) (plane ρ u X)) = _
  simp_rw [eval_eq _ _ hX]
  rw [a _ _,plane_identity u p]


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
