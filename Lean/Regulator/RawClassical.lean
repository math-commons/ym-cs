import LinkFields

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

variable (p : 0 ≤ ρ) (e : ρ ≤ 1/128) (a : l.val * ρ ≤ 1/6656)


def facePrice (r ρ : ℝ) := Real.exp (r * (2*1)) * (64*ρ)^2
def mismatchPrice (l : ℕ+) (r ρ : ℝ) := Real.exp (r * (2*13)) * (1100*l.val*ρ)^2

include d p
include e in
theorem face_rows :
    ∃ L : Edge l M → Series (Letter l M),
    (∀ i, cost (w (marks l M) hr {scaledSite l i.1}) (L i) ≤ facePrice r ρ) ∧
    ∀ (v : Letter l M → ℝ) hv i, evaluate (unitPoint v hv) (L i) =
      ↑(defect (face (rawPoint (b • (jointCL l M v).2)) i.1 (i.2+1) (i.2+2))) := by
  have f (i : Edge l M) := local_row (marks l M) hr (by norm_num : (0:ℝ) ≤ 1)
    (plaquette_bound (innerSite l M) p e i.1 (i.2+1) (i.2+2))
    (YMCS.MeanSeries.face_local (scaledSite l) one_step (center l M) (innerSite l M)
      (by intros; rfl) ρ i.1 (i.2+1) (i.2+2)) (data_fit hr d)
  refine ⟨_,fun i => (f i).1,?_⟩
  intro v hv i
  obtain ⟨k,h,z,_⟩ := data_eval d v hv
  rw [(f i).2.1 _ _ k h,faceAt,z]

include a in
theorem mismatch_rows :
    ∃ L : Site M × Axis → Series (Letter l M),
    (∀ i, cost (w (marks l M) hr {corner l M i.1}) (L i) ≤ mismatchPrice l r ρ) ∧
    ∀ (v : Letter l M → ℝ) hv i, evaluate (unitPoint v hv) (L i) =
      ↑(defect (lag l M (rawPoint (b • (jointCL l M v).2))
        (lift (b • (jointCL l M v).1)) i)) := by
  obtain ⟨D,u⟩ := loss_local l M (scaledSite l) unit_step (center l M)
    (innerSite l M) (outerSite l M) (by intros; rfl) (by intros; rfl) p a
  have f (i : Site M × Axis) := local_row (marks l M) hr (by norm_num : (0:ℝ) ≤ 13)
    (u i).1 (u i).2 (data_fit hr d)
  refine ⟨_,fun i => (f i).1,?_⟩
  intro v hv i
  obtain ⟨k,h,z,q⟩ := data_eval d v hv
  rw [(f i).2.1 _ _ k h,lossAt,z,q]


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
