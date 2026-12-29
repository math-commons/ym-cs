import WilsonStart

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

variable (old : Solved τ (fine l M) β C A)
  (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (bound : Moment (anchor l M) (inverse H) α D) (e : r ≤ α)
  (s : Ready R D₀ K ρ)
  (c : Controlled P D h R D₀ ρ)
  (hl : 2 ≤ l.val)


def Charts (H : Form (bare l M τ (normalizedAction β A) 1 1))
    (B : Branch l M β τ A) (G : Dens (fine l M))
    (h : 0 < r) (D R D₀ δ ρ t : ℝ) :=
  ∃ (P : Background l M) (L : Lift l M) (η : ℝ), 0 < η ∧
    Reference P L D h R D₀ δ ∧ LocalScore H P ∧ LocalData B (adjusted P L ρ) G t η

def Stable (h : 0 < r) (K R D₀ ρ t : ℝ) (B : Branch l M β τ A)
    (G : Dens (fine l M)) (H : Form (bare l M τ (normalizedAction β A) 1 1)) :=
  ∃ (P : Background l M) (X Z : Displacement l M),
    ClosedStep H P (inherited P.angled G) X Z h (3*R) D₀ K ρ ∧
    Carries h K ρ t (β/l.val) B.output (result P (inherited P.angled G) X)

include old bound e hl in
theorem transfer (tiny : 0 < t) (z : Ready (3*R) D₀ K ρ) (u : ρ ≤ 1) (y : R*ρ ≤ δ/2)
    (v : Carries h K ρ t β A G) (j : Charts H B G h D R D₀ δ ρ t) :
    Stable h K R D₀ ρ t B G H := by
  obtain ⟨P,L,η,a,c,f,d⟩ := j
  have t := control h P L z.positive u c y z.room
  have q := score_scale H P z.positive u L f
  obtain ⟨X,Z,m⟩ := physical_step B h (adjusted P L ρ) G H bound e z t hl tiny a q d old v
  exact ⟨_,X,Z,m⟩

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
