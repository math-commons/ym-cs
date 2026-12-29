import PhysicalMatrix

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

def forceAt := P.force + extra H P.coefficient (inherited P.angled G)

variable (cap : Reference P L D h R D₀ δ) (f : LocalScore H P)
    (small : R*ρ ≤ δ/2) (d : LocalData B (adjusted P L ρ) G t η)
    (a : 0 < η) (m : 0 < t) (v : Describes t β A G)

include cap s e small in
lemma adjusted_box (i : AngleSlot (fine l M)) : ‖(adjusted P L ρ).angled i‖ ≤ 1 := by
  have q : accepts h.le δ (adjusted P L ρ).angled := fun j =>
    (addCost _ _ _).trans ((add_le_add (cap.linear j)
      (AnalyticHistory.residual_bound s e _ _ (cap.angles j))).trans (by linarith))
  exact (row_norm _ _ _ _ q i).trans cap.bound.2.1

include cap f s e small d old m v in
theorem actual_scale : -4*P.coefficient*η^2 = 1 := by
  have z := trial_from_input B _ G old v d (adjusted_box h P L s e cap small)
  exact normalization B (adjusted P L ρ) _ H old m z (score_scale H P s e L f)
    (adjusted_order h P L s e cap) fun j =>
      (inherited_order B _ G d j).smaller (by decide)

include cap f s e small d old m v a in
theorem actual_metric {X : Displacement l M}
    (j : AtCenter H B (adjusted P L ρ) G t η X h (3*R) ρ) :
    Represents B H t (scoreMatrix (forceAt (adjusted P L ρ) G H) X) :=
  represents B (adjusted P L ρ) H old m a (actual_scale B h P G L H old s e cap f small d m v) j.1

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
