import SpectralDisk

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

variable {Λ q ε C₀ : ℝ}

variable (S : SeriesMat l M)

lemma shift_identity :
    spectralArg Λ (movingForm W Y S) =
      unitMat (HighForm.Series.step W.op Λ) + (-Λ⁻¹) • change W Y S := by
  rw [unit_step,spectralArg,change,smul_sub,neg_smul,neg_smul]
  abel

lemma perturb_nn (a : 0 ≤ D) (p : 0 ≤ p₀) (b : 0 ≤ q₀) :
    0 ≤ perturb D p₀ q₀ := by
  unfold perturb width
  positivity

def allowance (Λ D p q : ℝ) := Λ⁻¹ * perturb (3*D) p q

lemma shifted_price (a : 0 ≤ D₁) (p : 0 ≤ p₀) (b : 0 ≤ q₀)
    (k : 0 < Λ) (w : Moment (anchor l M) W.op r D₁)
    (u : Rows loc (rawMark l M) hr p₀ Y)
    (g : KernelRows.Rows (geo l M hr) S q₀) :
    KernelRows.Rows (geo l M hr) ((-Λ⁻¹) • change W Y S) (allowance Λ D₁ p₀ q₀) := by
  have e := KernelRows.scale (cost_bound W hr Y S (by positivity) p b
    (vacuum_price hr W.op w) u g) (-Λ⁻¹)
  rw [abs_neg,abs_of_pos (by positivity)] at e
  exact e

theorem power_change (a : 0 ≤ D₁) (p : 0 ≤ p₀) (b : 0 ≤ q₀)
    (k : 0 < Λ) (w : Moment (anchor l M) W.op r D₁)
    (u : Rows loc (rawMark l M) hr p₀ Y)
    (g : KernelRows.Rows (geo l M hr) S q₀)
    (x : 0 ≤ C₀) (y : 0 ≤ q)
    (d : ∀ n : ℕ, KernelRows.Rows (geo l M hr) (unitMat (HighForm.Series.step W.op Λ)^n)
      (C₀*q^n)) (v : q+C₀*allowance Λ D₁ p₀ q₀ ≤ ε) (n : ℕ) :
    KernelRows.Rows (geo l M hr) (spectralArg Λ (movingForm W Y S)^n) (C₀*ε^n) := by
  rw [shift_identity]
  have nn : 0 ≤ allowance Λ D₁ p₀ q₀ :=
    mul_nonneg (by positivity) (perturb_nn (by positivity) p b)
  have e := shifted_price W hr Y S a p b k w u g
  exact KernelRows.mono (PowerRows.decay x y nn d e n)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v n) x)

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
