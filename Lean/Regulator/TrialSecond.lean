import TotalOrders
import TrialOrder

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


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

def quadratic (η : ℝ) (x : Slot l M → ℝ) :=
  η^2 / 2 * inner ℝ (W.op (vector x)) (vector x)

lemma trial_line (t : ℝ) :
    trial B θ η 0 (t • x) = (θ^2)⁻¹ *
      energy l M β τ A (0,t • ((η*θ) • vector x)) := by
  have v : vector (t • x) = t • vector x := rfl
  rw [trial,view,atField,map_zero,smul_zero,highField,atField,map_zero,smul_zero,
    map_zero,zero_add,v,smul_comm (η*θ)]

include old in
theorem trial_second (a : 0 < θ) :
    Tendsto (fun t : ℝ => ((trial B θ η 0 (t • x) : ℂ) - (trial B θ η 0 0 : ℂ))/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (quadratic H η x : ℂ)) := by
  have e := (chart_second old H ((η*θ) • vector x)).const_mul ((θ^2)⁻¹ / 2)
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,
    show (θ^2)⁻¹ / 2 * (η*θ*((η*θ)*inner ℝ (H.op (vector x)) (vector x))) =
      quadratic H η x by unfold quadratic; field_simp] at e
  have v : trial B θ η 0 0 =
      (θ^2)⁻¹ * energy l M β τ A (0,0) := by
    simpa only [zero_smul] using (trial_line B x (η := η) (θ := θ) 0)
  refine ((Complex.continuous_ofReal.tendsto _).comp e).congr' ?_
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp_apply,trial_line,v,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
