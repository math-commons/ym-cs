import PowerLog
import RootReadout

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

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {p₀ q₀ : ℝ}

variable (T : Op l M) {m γ D₁ : ℝ} {n₀ : ℕ}
open YMCS.SpectralRows

variable {Z V : SeriesMat l M} (v : Value (AngleSlot M →₀ ℕ))

open YMCS.TraceSeries
variable {C₀ : ℝ} (a : 0 ≤ C₀) (q : 0 ≤ q₀) (w : q₀ < 1)
    (g : ∀ n : ℕ, KernelRows.Rows (geo l M hr) (Z ^ n) (C₀*q₀^n))

include a q w g in
theorem log_sum :
    HasSum (fun n => TraceSeries.coeff n • Z^(n+1)) (logs Z) ∧
    KernelRows.Rows (geo l M hr) (logs Z) (C₀*(1-q₀)⁻¹*q₀) := by
  have h := ((hasSum_geometric_of_lt_one q w).mul_left C₀).mul_right q₀
  obtain ⟨Y,p,b⟩ := KernelRows.series h
    (T := fun n => TraceSeries.coeff n • Z^(n+1)) (g := geo l M hr) (fun n => by
      refine KernelRows.mono (KernelRows.scale (g (n+1)) _) ?_
      rw [abs_of_nonneg (TraceSeries.coeff_nonneg _),pow_succ,← mul_assoc C₀]
      exact mul_le_of_le_one_left (by positivity) (TraceSeries.coeff_small n))
  rw [logs,p.tsum_eq]
  exact ⟨p,b⟩

include a q w g in
theorem moving_trace :
    evaluate v (logs Z).trace = ∑' n : ℕ, TraceSeries.coeff n • ((Jacobian.read v Z)^(n+1)).trace := by
  have t := (log_sum hr a q w g).1
  have b : Continuous (traceAddMonoidHom (Slot l M) (OutputSeries M)) := continuous_id.matrix_trace
  have e := (Evaluation.test v).hasSum (t.map (traceAddMonoidHom _ _) b)
  change HasSum (fun n : ℕ => evaluate v (Matrix.trace (TraceSeries.coeff n • Z^(n+1))))
    (evaluate v (logs Z).trace) at e
  rw [← e.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [trace_smul,map_smul,TraceSeries.trace_read,← read_power]
  rfl

open scoped Matrix.Norms.Operator in
include a q w g in
theorem moving_determinant :
    Complex.exp (-evaluate v (logs Z).trace) = (1-Jacobian.read v Z).det := by
  rw [moving_trace hr v a q w g]
  refine TraceSeries.log_of_powers (C := C₀) _ q (fun n => ?_) w
  rw [← read_power]
  exact TraceSeries.eval_bound v (g n) (by positivity)

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
