import ReferenceValue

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

variable {D₀ : ℝ} (P : Background l M)

variable (L : Lift l M) (s : 0 < ρ) (e : ρ ≤ 1)

variable (cap : Reference P L D h R D₀ δ)


include cap s e
theorem control (q : R*ρ ≤ δ/2) (m : 2*(3*R*ρ) ≤ 1/8) :
    Controlled (adjusted P L ρ) D h (3*R) D₀ ρ := by
  have p := cap.positive
  refine ⟨?_,?_,?_,?_,?_,cap.multiplier⟩
  · intro i
    have f := AnalyticHistory.residual_bound s e _ _ (cap.force i)
    rw [AnalyticHistory.residual,cap.nonlinear] at f
    exact f.trans (by nlinarith)
  · intro x
    have f := price_at s e (w loc h.le {Slice.corner l M x}) (P.quad x) 0
    rw [cap.quadratic,pow_zero,one_mul] at f
    exact f.trans ((cap.quad x).trans (by linarith))
  · intro x
    have f := price_at s e (w (marks l M) h.le {Slice.corner l M x}) (P.rest x) 1
    rw [cap.cubic,pow_one] at f
    exact f.trans ((mul_le_mul_of_nonneg_left (cap.rest x) s.le).trans (by nlinarith))
  · refine ⟨δ,cap.bound.1,cap.bound.2.1,cap.bound.2.2,?_⟩
    intro i
    exact (addCost _ _ _).trans ((add_le_add (cap.linear i)
      (AnalyticHistory.residual_bound s e _ _ (cap.angles i))).trans (by linarith))
  intro X u f
  exact reference_bound h P L s e cap X (fun i => (u i).trans (m.trans (by norm_num))) f

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
