import LineDensity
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
variable {D₂ : Domain (fine l M)} {incoming : AnalyticHistory.Family (fine l M)}
  (inv : Invariant D₂ (t/2) incoming)

include hc inv in
theorem value_rotation
    (p : localInterior D₂ (t/2) U₁)
    (q₁ : localInterior D₂ (t/2) (rotate (expand l M g₁) U₁)) :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      pairedValue _ _ W₂ k₁ t P₁.t z incoming
        (rayHigh s₁ P₁ (TwoFields.turn (Slice.high l M g₁) X₁) a) =
      pairedValue _ _ W₁ k₁ t P₁.t z incoming (rayHigh s₁ P₁ X₁ a) := by
  have h := cost_pair (V := V₀) (τ := τ) hc
  have f := h.self_of_nhds
  rw [map_zero] at f
  have v := perturb_limit s₁ P₁ X₁ (z := z) (HighForm.root W₁.symm)
  filter_upwards [v.eventually h,v.eventually (displaced_history inv p q₁)] with a c d
  have e := offset_rotation s₁ P₁ X₁ a W₁ W₂ hc (z := z)
  have r := vector_rotation s₁ P₁ X₁ a g₁
  have w (Y : Space2 l M) :
      displace l M (rotate (expand l M g₁) U₁) (Slice.change l M g₁ Y).ofLp =
      rotate (expand l M g₁) (displace l M U₁ Y.ofLp) := Slice.raw g₁ _
  simp only [pairedValue,physicalFactor,e,w,c,d,f,freeTerm,r,
    LinearIsometryEquiv.norm_map,haar_pair,determinant_rotated]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
