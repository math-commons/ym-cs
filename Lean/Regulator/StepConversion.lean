import ConvertedMaps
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

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable {Z : Displacement l M} {G : Dens (fine l M)}
  (H : Form (bare l M τ (normalizedAction β A) 1 1))
  {J : ℝ} {s : ℝ} (hs : 0 < s)

def expense (ρ R J δ : ℝ) := ((14*R+4*J)/(1-δ))*ρ

structure Arrows (hs : 0 < s) (R J δ ρ : ℝ) (L : Lift l M) (Y : Transition l M)
    (S V : AnalyticHistory.Map (fine l M) M) : Prop where
  ref : S.rows = reference L
  full : V.rows = Y
  refCell : S.dest = parent l M
  fullCell : V.dest = parent l M
  cost : CloseMaps hs (cellCost s l) (expense ρ R J δ) S V

theorem convert (hl : 2 ≤ l.val) (le : s ≤ r) (cap : Reference P L D h R D₀ δ)
    (w : δ ≤ 1/4) (z : Ready (3*R) D₀ K ρ) (a : ρ ≤ 1) (b : R*ρ ≤ δ/2)
    (q : 0 ≤ J) (e : J*ρ ≤ 1/4)
    (u : Rows (fineMark M) (fineMark M) h.le (J*ρ) T)
    (v : Rows (fineMark (fine l M)) (fineMark (fine l M)) h.le (J*ρ) U)
    (m : ClosedStep H (adjusted P L ρ) (inherited (adjusted P L ρ).angled G) X Z
      h (3*R) D₀ K ρ) :
    ∃ S V, Arrows hs R J δ ρ L (canonical (pass (adjusted P L ρ).angled X T) U) S V := by
  have y := z.positive
  have p := z.base
  have r₁ := cap.positive
  obtain ⟨f,g,t⟩ := raw h cap y a b u (by linarith) m.1.shifted
    (by linarith [z.room]) (by positivity) (by positivity)
  obtain ⟨j,k,l₁⟩ := wrap h.le hl g w f t v e
  obtain ⟨S,V,d₁,d₂,x₁,x₂,c₁⟩ := make h.le s hs le j k l₁ (by linarith) (by positivity)
  refine ⟨S,V,d₁,d₂,x₁,x₂,?_⟩
  rwa [expense,show (14*R+4*J)/(1-δ)*ρ = 2*(ρ*R+(2*(3*R*ρ)+J*ρ)+J*ρ)/(1-δ) by ring]

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
