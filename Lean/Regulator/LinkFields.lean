import RawFields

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

open Angular
variable {ρ b : ℝ}

variable {T : Axis → Series Axis} (d : Recipe ρ b T)
    (v : Letter l M → ℝ) (hv : ∀ j, |v j| ≤ 1)


include d in
theorem data_eval :
    (∀ j, |params ρ b v j| ≤ 1) ∧
    (∀ j, evaluate (unitPoint v hv) (dataRows l M T j) = (params ρ b v j:ℂ)) ∧
    linksOf (angles (innerSite l M) ρ (params ρ b v)) = rawPoint (b • (jointCL l M v).2) ∧
    linksOf (angles (outerSite l M) ρ (params ρ b v)) = lift (b • (jointCL l M v).1) := by
  have hr : 0 ≤ (0:ℝ) := le_rfl
  have f := fun e => read_one hr d _ _ _ (free_fit hr e)
    (unitPoint v hv) _ (free_eval v hv e)
  have g := fun e => read_one hr d _ _ _ (coarse_fit hr e)
    (unitPoint v hv) _ (coarse_eval v hv e)
  refine ⟨?_,?_,?_,?_⟩
  · rintro (j|j)
    · exact (f j.1).1 j.2
    exact (g j.1).1 j.2
  · rintro (j|j)
    · exact (f j.1).2.1 j.2
    exact (g j.1).2.1 j.2
  · rw [rawPoint,fill_scale]
    exact funext fun e => (f e).2.2
  exact funext fun e => (g e).2.2

lemma one_step (x : Site (fine l M)) (i : Axis) :
    dist (scaledSite l x) (scaledSite l (x + Prediction.d _ i)) ≤ 1 :=
  (unit_step (l := l) (M := M) x i).trans (div_le_one_of_le₀ (by exact_mod_cast l.property) (by positivity))


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
