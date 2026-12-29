import StationaryEvaluation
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

lemma matrix_covariance
    (W₁ : Form (bare l M τ (normalizedAction β A) V₀ U₁))
    (W₂ : Form (bare l M τ (normalizedAction β A) (rotate g₁ V₀)
      (rotate (expand l M g₁) U₁)))
    (hc : Previous (normalizedAction β A) U₁ g₁) :
    mat W₂.op * mat (rotation g₁) = mat (rotation g₁) * mat W₁.op := by
  rw [← product,← product]
  congr 1
  apply LinearMap.ext
  intro x
  exact HighForm.conjugate W₁.symm W₂.symm W₁.second W₂.second (cost_pair hc) x

theorem read_half (v : InputValue M)
    (y : Box u) (f : ∀ F, Scalar.value (subst F (front T)) u = evaluate v F) :
    Scalar.value (halfLog T Z Λ j₁) u = (1/2:ℝ) • colourTrace j₁ (Jacobian.read v (logMat Λ Z)) := by
  rw [← Scalar.read _ _ y,halfLog,map_smul,map_sum]
  congr 1
  exact sum_congr rfl fun i _ => (Scalar.read u _ y).trans (f _)

include a q₁ sp in
theorem stationary_log_pair
    (d : StationTest A β τ t Z T V₀ U₁)
    (e : StationTest A β τ t Z T (rotate g₁ V₀) (rotate (expand l M g₁) U₁))
    (hc : Previous (normalizedAction β A) U₁ g₁)
    (hu : Box (Link.angular (t/2) V₀)) (hv : Box (Link.angular (t/2) (rotate g₁ V₀))) :
    Scalar.value (halfLog T Z Λ j₁) (Link.angular (t/2) (rotate g₁ V₀)) =
    Scalar.value (halfLog T Z Λ j₁) (Link.angular (t/2) V₀) := by
  obtain ⟨v,W₁,h₁,d₁⟩ := d
  obtain ⟨w,W₂,h₂,d₂⟩ := e
  rw [read_half _ _ T w hv d₂,read_half _ _ T v hu d₁]
  congr 1
  exact colour_log_invariant hr B g₁ j₁ v w a q₁ sp (by
    rw [h₁,h₂]
    exact matrix_covariance g₁ _ _ hc)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
