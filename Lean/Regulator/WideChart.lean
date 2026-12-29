import WidePrice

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

lemma data_congr {Q : Background l M} (a : P.low = Q.low) (f : P.quad = Q.quad)
    (g : P.rest = Q.rest) (w : P.angled = Q.angled) :
    LocalData B P G θ η ↔ LocalData B Q G θ η := by
  simp only [LocalData,lowAt,readsAngles,a,f,g,w]

include s e p u₀ in
theorem twice (j : JetOf b β A J) (g : Physical B P L b η J)
    (a : ∀ i, degreePart 1 (L i) = L i) (n : ∀ i, Starts 2 (P.angled i))
    (q : ∀ y, degreePart 2 (P.quad y) = P.quad y)
    (v : Describes ((ρ*σ)*b) β A G) :
    LocalData B (adjusted (assembleScore H (shrink P σ) (enlarged P σ)) L ρ) G ((ρ*σ)*b) η := by
  have m : σ ≤ 1 := by linarith
  have d := physical_scale B P G L (mul_pos s p) (mul_le_one₀ e p.le m) j g a n v
  refine (data_congr B _ G ?_ ?_ ?_ ?_).mpr d
  · exact funext fun i => pair_energy s e p m (P.low i)
  · exact funext fun i => (fixed_part s e (q i)).trans
      (fixed_part (mul_pos s p) (mul_le_one₀ e p.le m) (q i)).symm
  · funext i
    change energyAt ρ (dilate (1/4) (boost σ (P.rest i))) = _
    rw [boost_exact p (by linarith), pair_energy s e p m]
    rfl
  · exact funext fun i => congrArg (L i + ·) (pair_residual s e p m (P.angled i))

include s e p u₀ in
theorem charts_from_wide (f : r ≤ α) (m : Moment (anchor l M) (inverse H) α D)
    (old : Solved τ (fine l M) β C A) (hb : 0 < b)
    (j : JetOf b β A J) (w : Physical B P L b η J) (g : Bounds P L D h R D₀ δ)
    (t : D₀*(64*σ*R) ≤ 1/8) (small : R*ρ ≤ δ/2) (room : 2*(3*R*ρ) ≤ 1/8)
    (aη : 0 < η) (n : 4*P.coefficient*η^2 = -1)
    (v : Describes ((ρ*σ)*b) β A G) :
    Charts H B G h D R D₀ δ ρ ((ρ*σ)*b) := by
  exact build B h (shrink P σ) (enlarged P σ) G L H f m (by positivity) s e old v
    (budget h P L p u₀ g t) g.homogeneous small room aη n
    (twice B P G L H s e p u₀ j w g.exact_linear g.higher g.homogeneous v)

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
