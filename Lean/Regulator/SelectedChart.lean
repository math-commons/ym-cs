import SelectedTrial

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

def ChartFor (L : Lift l M) (H : Form (bare l M τ (normalizedAction β A) 1 1))
    (B : Branch l M β τ A) (G : Dens (fine l M))
    (h : 0 < r) (D R D₀ δ ρ t : ℝ) :=
  ∃ P : Background l M, ∃ η, 0 < η ∧
    Reference P L D h R D₀ δ ∧ LocalScore H P ∧ LocalData B (adjusted P L ρ) G t η

theorem build_for (e : r ≤ α) (g : Moment (anchor l M) (inverse H) α D)
    (p : 0 < θ) (s : 0 < ρ) (t : ρ ≤ 1)
    (old : Solved τ (fine l M) β C A) (v : Describes θ β A G)
    (f : Budget P U L D h R D₀ δ K) (a : ∀ y, degreePart 2 (P.quad y) = P.quad y)
    (small : R*ρ ≤ δ/2) (room : 2*(3*R*ρ) ≤ 1/8)
    (aη : 0 < η) (n : 4*P.coefficient*η^2 = -1)
    (d : LocalData B (adjusted (assembleScore H P U) L ρ) G θ η) :
    ChartFor L H B G h D R D₀ δ ρ θ := by
  have b := first_price H h P U L e g f
  have w := local_from_energy B h _ G L H p s t old v b small room a d
  exact ⟨_,η,aη,b,assembled_local H P U (cancels H P n w),d⟩

include s e p u₀ in
theorem chart_for_wide (f : r ≤ α) (m : Moment (anchor l M) (inverse H) α D)
    (old : Solved τ (fine l M) β C A) (hb : 0 < b)
    (j : JetOf b β A J) (w : Physical B P L b η J) (g : Bounds P L D h R D₀ δ)
    (t : D₀*(64*σ*R) ≤ 1/8) (small : R*ρ ≤ δ/2) (room : 2*(3*R*ρ) ≤ 1/8)
    (aη : 0 < η) (n : 4*P.coefficient*η^2 = -1)
    (v : Describes ((ρ*σ)*b) β A G) :
    ChartFor L H B G h D R D₀ δ ρ ((ρ*σ)*b) := by
  exact build_for B h (shrink P σ) (enlarged P σ) G L H f m (by positivity) s e old v
    (budget h P L p u₀ g t) g.homogeneous small room aη n
    (twice B P G L H s e p u₀ j w g.exact_linear g.higher g.homogeneous v)

theorem selected_chart (old : Solved τ (fine l M) β C A)
    (hb : 0 < b) (k : Fits R D₀ δ σ ρ)
    (m : Moment (anchor l M) (inverse H) r D)
    (v : Describes ((ρ*σ)*b) β A G) (w : TrialFor L B h D R D₀ δ b) :
    ChartFor L H B G h D R D₀ δ ρ ((ρ*σ)*b) := by
  obtain ⟨T,J,rfl,u,j,g,n⟩ := w
  obtain ⟨p,w,t,s,e,a,b₁⟩ := k
  exact chart_for_wide B h T.pack G T.linear H s e p w le_rfl m old hb j g n t a b₁ u (T.units u) v

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
