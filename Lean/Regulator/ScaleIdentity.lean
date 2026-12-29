import VacuumDerivative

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

lemma some_slot (l : ℕ+) (M : Shape) : Nonempty (Slot l M) := by
  have h : 0 < Fintype.card (Free l M) := by
    rw [free_count]
    positivity
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp h
  exact ⟨(j,0)⟩

variable (model : TrialIdentity B P U ρ η) (linkage : LocalScore H P)
    (f : ∀ j, Starts 2 (P.force j)) (g : ∀ y, Starts 3 (U y))

include s model linkage f g old in
theorem normalization : -4*P.coefficient*η^2 = 1 := by
  obtain ⟨j⟩ := some_slot l M
  have a : ContDiffAt ℝ ω (energy l M β τ A) (view B ρ η 0 0) := by
    rw [origin]
    exact regular_energy old
  have e := (jacobian H B P 0 0 s j j a).unique
    (identity_derivative H B P U j model linkage f g)
  rw [raw,origin,chart_hessian B old H,left,pulse_diag,mul_one] at e
  exact_mod_cast e

include s e in
lemma adjusted_order (cap : Reference P L D h R D₀ δ) (i : Slot l M) :
    Starts 2 ((adjusted P L ρ).force i) := by
  have t := starts_iff.mpr (cap.nonlinear i)
  exact (t.radial s.le e).times _

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
