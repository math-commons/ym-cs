import StationaryInvariance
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

variable {m Λ D₁ q J₀ : ℝ}

open YMCS.SpectralRows
variable (g₁ : Frames M) (j₁ : Free l M)
  (Z₁ Z₂ : Matrix (Slot l M) (Slot l M) ℂ)
variable {Z : SeriesMat l M} {C₀ q₀ : ℝ}
  (v₁ v₂ : Value (AngleSlot M →₀ ℕ))
  (a : 0 ≤ C₀) (q₁ : 0 ≤ q₀)
  (sp : Spectral B t m Λ C₀ q₀ hr Z)
open Conversion YMCS.Ward
variable (T : Fields M) (cut : Rows (fineMark M) (fineMark M) hr c T)
  (small : c ≤ 1) (ang : ConversionAt Angular.test (t/2) T)
variable (ht : 0 < τ) (p₀ : 0 < t) {V₀ : Field M} {U₁ : Field (fine l M)}

include sp a q₁ in
theorem real_log {O : Op l M} (v : InputValue M) (e : Jacobian.read v Z = mat O) :
    ∃ d : ℝ, evaluate v (logMat Λ Z).trace = d := by
  let f : ℕ → ℝ := fun n => TraceSeries.coeff n *
    ∑ i : Slot l M, ((HighForm.Series.step O Λ ^ (n+1)) (pulse i.1 i.2)) i.1 i.2
  refine ⟨∑' n, f n,?_⟩
  rw [logMat,moving_trace hr v a q₁ sp.upper sp.series,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [read_argument O v e,← mat_power,Matrix.trace]
  simp only [f,Complex.ofReal_mul,Complex.ofReal_sum,Complex.real_smul,Matrix.diag_apply,mat,
    Matrix.of_apply]

include a q₁ sp in
theorem positive_determinant {O : Op l M} (v : InputValue M) (e : Jacobian.read v Z = mat O) :
    ∃ d : ℝ, 0 < d ∧
      Complex.exp ((1/2:ℝ) • evaluate v (logMat Λ Z).trace) = d ∧
      (d:ℂ)^2 * (Λ⁻¹ • mat O).det = 1 := by
  obtain ⟨x,r⟩ := real_log hr B a q₁ sp v e
  have k := sp.det v
  rw [e] at k
  refine ⟨Real.exp (1/2*x),Real.exp_pos _,?_,?_⟩
  · rw [r,Complex.ofReal_exp,Complex.ofReal_mul,Complex.real_smul]
  · rw [← k,r,Complex.ofReal_exp,Complex.ofReal_mul,pow_two,← Complex.exp_add,
      ← Complex.exp_add]
    push_cast
    rw [show (1/2:ℂ)*x + 1/2*x + -x = 0 by ring,Complex.exp_zero]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
