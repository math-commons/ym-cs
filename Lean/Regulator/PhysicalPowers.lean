import OperatorPowers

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

variable (b₁ : T.IsSymmetric) (b₂ : HighForm.Series.Bounds T m K)
    (k₁ : 0 < K) (mk : m ≤ K) (k₂ : 0 ≤ D₁)
    (moment : Moment (anchor l M) T γ D₁)
    (sl : ((n₀:ℝ)+1)*(2*r) ≤ γ)
    (qp : 0 ≤ q₀)
    (ratio : 3*(1+K⁻¹*D₁) * HighForm.Series.rate m K ^ n₀ ≤ q₀^(n₀+1))

include b₁ b₂ k₁ mk in
lemma ordinary (n : ℕ) :
    ‖(mat (HighForm.Series.step T K)^n) i j‖ ≤ (HighForm.Series.rate m K)^n := by
  have g := powers b₁ b₂ k₁ mk (pulse j.1 j.2) n
  rw [← mat_power,mat,Matrix.of_apply,Complex.norm_real]
  rw [pulse,PiLp.norm_single,axis_norm,mul_one] at g
  exact (PiLp.norm_apply_le _ _).trans ((PiLp.norm_apply_le _ _).trans g)

include b₁ b₂ k₁ mk k₂ h moment sl qp ratio in
theorem physical_powers (n : ℕ) :
    KernelRows.Rows (geo l M h.le) (unitMat (HighForm.Series.step T K)^n)
      ((3*highShell l r)*q₀^n) := by
  have x : 0 ≤ 3*(1+K⁻¹*D₁) := by positivity
  have w := moment_step (slow T moment sl) k₁
  have g := KernelRows.power (vacuum_price (by positivity) _ w) x n
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (slot_shell h i) (pow_nonneg qp n))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j _
  have a := KernelRows.atEntry g i j
  simp only [geo,unitMat,atPower,atomCost,SpatialCost.atZero] at a ⊢
  exact interpolate x (low k₁ mk) qp (norm_nonneg _) ratio n
    (ordinary i j T b₁ b₂ k₁ mk n) a

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
