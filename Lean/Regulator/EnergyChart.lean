import TrialCancellation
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

/-- On the actual branch the pure quadratic rows determine the cancellation.
The score is never tested as an independent input. -/
theorem local_from_energy (p : 0 < θ) (s : 0 < ρ) (e : ρ ≤ 1)
    (old : Solved τ (fine l M) β C A) (v : Describes θ β A G)
    (b : Reference P L D h R D₀ δ)
    (small : R*ρ ≤ δ/2) (room : 2*(3*R*ρ) ≤ 1/8)
    (a : ∀ y, degreePart 2 (P.quad y) = P.quad y)
    (d : LocalData B (adjusted P L ρ) G θ η) :
    ∀ x, Box x → quadValue P x = (quadratic H η x:ℂ) := by
  obtain ⟨_,_,m,_,y⟩ := (control h P L s e b small room).lift
  have w := trial_from_input B _ G old v d (fun i => (row_norm _ _ _ _ y i).trans m)
  have q : (adjusted P L ρ).quad = P.quad := funext fun j => fixed_part s e (a j)
  have z (j) : Starts 3 ((adjusted P L ρ).rest j) := by
    exact ((starts_iff.mpr (b.cubic j)).radial s.le e).times _
  intro x hx
  have k := true_quadratic B (adjusted P L ρ) _ x H old hx p w
    (by rw [q]; exact a) z (fun j => (inherited_order B _ G d j).smaller (by decide))
  simpa only [quadValue,q] using k

theorem build (e : r ≤ α) (g : Moment (anchor l M) (inverse H) α D)
    (p : 0 < θ) (s : 0 < ρ) (t : ρ ≤ 1)
    (old : Solved τ (fine l M) β C A) (v : Describes θ β A G)
    (f : Budget P U L D h R D₀ δ K) (a : ∀ y, degreePart 2 (P.quad y) = P.quad y)
    (small : R*ρ ≤ δ/2) (room : 2*(3*R*ρ) ≤ 1/8)
    (aη : 0 < η) (n : 4*P.coefficient*η^2 = -1)
    (d : LocalData B (adjusted (assembleScore H P U) L ρ) G θ η) :
    Charts H B G h D R D₀ δ ρ θ := by
  have b := first_price H h P U L e g f
  have w := local_from_energy B h _ G L H p s t old v b small room a d
  exact ⟨_,L,η,aη,b,assembled_local H P U (cancels H P n w),d⟩

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
