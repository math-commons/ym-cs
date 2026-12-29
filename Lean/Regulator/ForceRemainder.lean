import ScoreAlphabet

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

open YMCS.Degrees

include old ht in
theorem evaluate_nl (repr : Represents β τ A b G) (p : 0 < b) (s : 0 < σ) (d : σ ≤ 1)
    (v : Letter l M → ℝ) (hv : ∀ j, |v j| ≤ 1) (i : Slot l M) :
    evaluate (unitPoint v hv) (nl H σ G i) =
    componentCL i.1 i.2
      ((jointCL l M v).2 - response B (jointCL l M v).1 -
        (σ*b)⁻¹ • inverse H (grad l M β τ A ((σ*b) • jointCL l M v))) := by
  let w := (jointCL l M v).2 - response B (jointCL l M v).1
  let Z := grad l M β τ A ((σ*b) • jointCL l M v)
  let X := H.op w - (σ*b)⁻¹ • Z
  have a (j : Slot l M) : evaluate (unitPoint v hv) (residual σ (G j)) =
      (X j.1 j.2:ℂ) := by
    rw [AnalyticHistory.residual,map_smul,tail_read (repr j) (smooth old _ _) (vanish B old _ _) v hv s.le d,
      force_derivative B old ht H,force,map_smul (jointCL l M)]
    change σ⁻¹ • ((-b⁻¹) • componentCL j.1 j.2 Z -
        (σ*b) • (-b⁻¹) • componentCL j.1 j.2 (H.op w)) =
      componentCL j.1 j.2 (H.op w - (σ*b)⁻¹ • Z)
    rw [map_sub (componentCL j.1 j.2),map_smul (componentCL j.1 j.2),smul_sub,smul_smul,smul_smul,smul_smul,
      show σ⁻¹ * -b⁻¹ = -(σ*b)⁻¹ by field_simp,
      show σ⁻¹ * (σ*b) * -b⁻¹ = -1 by field_simp,neg_smul,neg_one_smul]
    abel
  rw [nl,combine_real H _ _ X a]
  dsimp only [X]
  rw [map_sub (inverse H),left,map_smul (inverse H)]
  rfl


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
