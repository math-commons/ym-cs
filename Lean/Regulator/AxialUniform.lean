import AxialCorners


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


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Axial

def cornerCost (γ c D : ℝ) := c + 6*Real.exp (γ*7)*(D*faceStart γ)

theorem uniform_straight (ht : 0 < τ) (p : 0 ≤ D) :
    ∃ γ T, 0 < γ ∧ 0 ≤ T ∧
    ∀ {l : ℕ+} {r : ℝ}, 2 ≤ l.val → 0 < r → r ≤ γ →
      FaceTest l τ r D → StraightAt l τ r T := by
  obtain ⟨γ,c,g,a,w⟩ := uniform_prediction ht
  refine ⟨γ,cornerCost γ c D,g,by unfold cornerCost faceStart; positivity,?_⟩
  intro l r hl hr₁ d e n M β C A st B
  have t := w hl (Inputs.solved st) B
  have u := straight_lift hr₁.le B (e st B) (fun x j k =>
    (small_rate _ _ d).trans (t x j k))
  intro y j k
  refine (u y j k).trans ?_
  unfold cornerCost faceStart
  gcongr

theorem uniform_links (ht : 0 < τ) (p : 0 ≤ D) :
    ∃ γ Z, 0 < γ ∧ 0 ≤ Z ∧
    ∀ {l : ℕ+} {r : ℝ}, 2 ≤ l.val → 0 < r → r ≤ γ →
      FaceTest l τ r D → Smooth l τ r (Z/l.val) := by
  obtain ⟨γ,c,g,a,w⟩ := uniform_straight ht p
  refine ⟨γ,constPrice γ c D,g,pos_factor γ a p,?_⟩
  intro l r hl hr₁ d e n M β C A st B
  obtain ⟨P,S,q⟩ := smooth hr₁.le e (w hl hr₁ d e) st B
  refine ⟨P,S,q.corner,fun i k => (q.row i k).trans ?_,q.identity⟩
  exact div_le_div_of_nonneg_right (charge_mono d p a 3).2 (by positivity)

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
