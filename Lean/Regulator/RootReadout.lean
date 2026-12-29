import ReadPowers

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

def RootSum (K : ℝ) (Z V : SeriesMat l M) :=
  HasSum (fun n : ℕ => ((Real.sqrt K)⁻¹ * HighForm.Series.c n) • (spectralArg K Z)^n) V

theorem read_root (a : RootSum K Z V) (e : Jacobian.read v Z = mat T)
    (b : T.IsSymmetric) (k : HighForm.Series.Bounds T m K) (p : 0 < m) (q : 0 < K) :
    Jacobian.read v V = mat (HighForm.root b) := by
  ext i j : 2
  have u := read_sum i j v a
  have d := (componentCL i.1 i.2).hasSum
    (HighForm.Series.expansion b k p q (pulse j.1 j.2))
  simp only [read_scaled,read_power,read_argument T v e] at u
  refine u.unique ?_
  convert! d using 1
  funext n
  rw [← mat_power,← mat_scaled]
  rfl

include hr in
theorem root_sum {C₀ : ℝ} (a : 0 ≤ C₀) (q : 0 ≤ q₀) (w : q₀ < 1)
    (g : ∀ n : ℕ, KernelRows.Rows (geo l M hr) (spectralArg K Z ^ n) (C₀*q₀^n)) :
    ∃ V, RootSum K Z V ∧ KernelRows.Rows (geo l M hr) V
        ((Real.sqrt K)⁻¹ * (C₀*(1-q₀)⁻¹)) := by
  have p : 0 ≤ (Real.sqrt K)⁻¹ := by positivity
  have f := ((hasSum_geometric_of_lt_one q w).mul_left C₀).mul_left (Real.sqrt K)⁻¹
  apply KernelRows.series f
  intro n
  obtain ⟨u,b⟩ := HighForm.Series.coeff n
  refine KernelRows.mono (KernelRows.scale (g n) _) ?_
  rw [abs_of_nonneg (mul_nonneg p u)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p b) (by positivity)

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
