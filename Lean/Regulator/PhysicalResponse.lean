import MovingDerivative
import JacobianResponse
import ClassicalOrbit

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



def AtCenter (t η : ℝ) (X : Displacement l M) (h : 0 < r) (R ρ : ℝ) :=
  let N := P.force + extra W P.coefficient (inherited P.angled G)
  Matches W B P t η N X ∧
    Jacobian.Response (SpatialCost.actual loc (rawMark l M) h.le) (scoreMatrix N X) (2*(R*ρ))

include bound e s c hl
theorem physical_response (tiny : 0 < t) (a : 0 < η) (score : LocalScore H P)
    (d : LocalData B P G t η) (old : Solved τ (fine l M) β C A)
    (v : Carries h K ρ t β A G) {X Z : Displacement l M}
    (st : ClosedStep H P (inherited P.angled G) X Z h R D₀ K ρ) :
    AtCenter H B P G t η X h R ρ := by
  have b := joint_step h P c s hl v.2
  rw [twice] at b
  obtain ⟨δ,_,m,_,j⟩ := c.lift
  have q := trial_from_input B P G old v.1 d (fun i => (row_norm _ _ _ _ j i).trans m)
  have g := extra_cost H h P bound e c s b
  have p := (Schur.history (tower_properties (data old).2.1).1).1
  have n : Rows loc (marks l M) h.le (2*(R*ρ))
      (P.force + extra H P.coefficient (inherited P.angled G)) :=
    fun i => (addCost _ _ _).trans ((add_le_add (c.source i) (g i)).trans (by linarith [s.force]))
  have small : Rows loc (rawMark l M) h.le (1/2) X :=
    fun i => (st.1.shifted i).trans (s.room.trans (by norm_num))
  refine ⟨moving_derivative H h.le B P _ X tiny a p q score
    (fun i => (n i).trans s.room) small st.1.full,?_⟩
  have y := Jacobian.matrix_bound loc (rawMark l M) h.le n (joins (half_bound h.le l M) small)
  exact Jacobian.response y (by have := s.positive; have := s.base; positivity)
    (s.room.trans (by norm_num))

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
