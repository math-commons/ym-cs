import CompatibleDisk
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

variable {η : ℝ} (hl : 2 ≤ l.val) (le : s ≤ r) (w : δ ≤ 1/4)
  (z : Ready (3*R) D₀ K ρ) (a : ρ ≤ 1) (small : R*ρ ≤ δ/2)
  (q : 0 ≤ J) (e : J*ρ ≤ 1/4) (disk : Disk t J) (k : t ≤ ρ)

def TransitionAt (l : ℕ+) (τ : ℝ) (h : 0 < r) (hs : 0 < s)
    (D K R D₀ δ J ρ t : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {A : Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)} {G : Dens (fine l M)},
    Solved τ (fine l M) β C A → Carries h K ρ t β A G →
    ∀ (B : Branch l M β τ A) (H : Form (bare l M τ (normalizedAction β A) 1 1)),
      Moment (anchor l M) (inverse H) r D →
      ∀ (P : Background l M) (L : Lift l M) (η : ℝ), 0 < η →
      Reference P L D h R D₀ δ → LocalScore H P → LocalData B (adjusted P L ρ) G t η →
      ∃ X Z, ClosedStep H (adjusted P L ρ) (inherited (adjusted P L ρ).angled G) X Z
        h (3*R) D₀ K ρ ∧
        Carries h K ρ t (β/l.val) B.output
          (result (adjusted P L ρ) (inherited (adjusted P L ρ).angled G) X) ∧
        Linked r s hs t ρ R J δ L (adjusted P L ρ) X

include hl le w z a small q e disk k
theorem transition : TransitionAt l τ h hs D K R D₀ δ J ρ t := by
  intro M β A C G old v B H bound P L η m c f d
  have o := control h P L z.positive a c small z.room
  have i := score_scale H P z.positive a L f
  obtain ⟨X,Z,x,y⟩ := physical_step B h (adjusted P L ρ) G H bound le_rfl z o hl
    disk.tiny m i d old v
  exact ⟨X,Z,x,y,link_step h H hs hl le c w z a small q e disk k x⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
