import TaylorProjection
import EnergyChart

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

/-- The fourth Taylor polynomial of the normalized compact action on each line. -/
def JetOf (θ β : ℝ) (A : Field M → ℝ) (J : (AngleSlot M → ℝ) → ℂ) :=
  ∀ v, Box v → Degrees.Jet.Contact 4
    (fun s => (normalized θ (normalizedAction β A) (s • v) : ℂ))
    (fun s => J (s • v))

theorem represented {A : Field M → ℝ} {V : Dens M} (a : Describes θ β A V) :
    JetOf θ β A (SeriesGradient.total (jet V)) := by
  intro v hv
  have t : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := v))).tendsto (0:ℝ)
  exact (Degrees.Jet.project V v hv 4).change ((t.eventually a).mono fun _ e => e.symm)

variable {A₀ : Field M → ℝ} {J : (AngleSlot M → ℝ) → ℂ}

lemma normalized_scale (F : Field M → ℝ) (k b : ℝ) :
    (normalized (k*b) F u : ℂ) = (((k^2)⁻¹:ℝ) : ℂ) * (normalized b F (k • u) : ℂ) := by
  rw [normalized,normalized,atField,atField,map_smul,smul_smul,mul_comm b k,← Complex.ofReal_mul]
  simp [mul_pow,mul_assoc]
  ring

theorem adjust_jet (j : JetOf b β A₀ J) (s : 0 < ρ) (e : ρ ≤ 1) :
    JetOf (ρ*b) β A₀ (fun v => (ρ^2)⁻¹ • J (ρ • v)) := by
  intro v hv
  have a := (j (ρ • v) (Degrees.inside _ hv (by rwa [abs_of_pos s]))).scale (((ρ^2)⁻¹:ℝ) : ℂ)
  simpa only [normalized_scale (b := b) (k := ρ),Complex.real_smul,smul_comm ρ] using a

theorem read_jet {V : Dens M} (j : JetOf b β A₀ J) (s : 0 < ρ) (e : ρ ≤ 1)
    (v : Describes (ρ*b) β A₀ V) (hu : Box u) :
    SeriesGradient.total (jet V) u = (ρ^2)⁻¹ • J (ρ • u) := by
  simpa only [one_smul] using ((represented v) u hu).unique ((adjust_jet j s e) u hu)

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
