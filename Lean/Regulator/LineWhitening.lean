import HighLinePair
import MatchedForms
import VaryingWeight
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

open YMCS.Vertices YMCS.Ward Conversion
variable {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁) (P₁ : Parameters)
  (X₁ : Modes l M) (a₁ : ℝ)
  {k₁ : ℤ} {z : ℝ}
  {F₀ : Field (fine l M) → ℝ} {V₀ : Field M}
  {U₁ : Field (fine l M)} {g₁ : Frames M}
  (W₁ : Form (bare l M τ F₀ V₀ U₁))
  (W₂ : Form (bare l M τ F₀ (rotate g₁ V₀) (rotate (expand l M g₁) U₁)))
  (hc : Previous F₀ U₁ g₁)

def rayHigh (s₁ : Scale l m₁ H₁) (P₁ : Parameters) (X₁ : Modes l M) (a : ℝ) :=
  a • atSource s₁ P₁ X₁

theorem vector_rotation (g : Frames M) :
    vector (rayHigh s₁ P₁ (TwoFields.turn (Slice.high l M g) X₁) a₁) =
    Slice.change l M g (vector (rayHigh s₁ P₁ X₁ a₁)) := by
  have f (X : Modes l M) : vector (rayHigh s₁ P₁ X a₁) =
      a₁ • ((P₁.t / scaleHigh s₁) • (WithLp.toLp 2 X : Space2 l M)) := rfl
  rw [f,f,map_smul,map_smul]
  rfl

include hc in
lemma offset_rotation :
    injection (HighForm.root W₂.symm) z
      (rayHigh s₁ P₁ (TwoFields.turn (Slice.high l M g₁) X₁) a₁) =
    Slice.change l M g₁ (injection (HighForm.root W₁.symm) z (rayHigh s₁ P₁ X₁ a₁)) := by
  have e := HighForm.transfer W₁.symm W₂.symm W₁.second W₂.second (cost_pair hc)
    (vector (rayHigh s₁ P₁ X₁ a₁))
  rw [injection,injection,vector_rotation,map_smul]
  rw [← e]

theorem direction_limit : Tendsto (rayHigh s₁ P₁ X₁) (𝓝 0) (𝓝 0) := by
  simpa [rayHigh] using!
    (continuous_id.smul (continuous_const (y := atSource s₁ P₁ X₁))).tendsto (0:ℝ)

theorem perturb_limit (O : Op l M) :
    Tendsto (fun a => injection O z (rayHigh s₁ P₁ X₁ a)) (𝓝 0) (𝓝 0) := by
  simp_rw [rayHigh,injection_scale]
  simpa using!
    (continuous_id.smul (continuous_const (y := injection O z (atSource s₁ P₁ X₁)))).tendsto (0:ℝ)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
