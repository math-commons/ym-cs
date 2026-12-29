import MatchedRoots
import MatrixIncrement
import PhysicalResponse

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



def Compared (X Z : Displacement l M) (h : 0 < r) (R D₀ K ρ : ℝ) :=
  Jacobian.Comparison (SpatialCost.actual loc (rawMark l M) h.le)
    (scoreMatrix P.force Z)
    (scoreMatrix (P.force + extra W P.coefficient (inherited P.angled G)) X)
    (2*(R*ρ)) (2*(D₀*(K*ρ^3)))

include bound e s c hl
theorem inherited_response (v : pays h.le (K*ρ^3) (tail G)) {X Z : Displacement l M}
    (st : ClosedStep H P (inherited P.angled G) X Z h R D₀ K ρ) :
    Compared H P G X Z h R D₀ K ρ := by
  have b := joint_step h P c s hl v
  rw [twice] at b
  have g := extra_cost H h P bound e c s b
  have v₁ := s.base
  have v₂ := s.positive
  have v₃ := s.charge
  have v₄ : 0 ≤ K := by linarith [s.initial]
  have a := Jacobian.increment loc (rawMark l M) h.le c.source g (by positivity)
    s.room (half_bound h.le l M) st.1.shifted st.1.unshifted st.1.close
  have m : Rows loc (marks l M) h.le (2*(R*ρ))
      (P.force + extra H P.coefficient (inherited P.angled G)) :=
    fun i => (addCost _ _ _).trans ((add_le_add (c.source i) (g i)).trans (by linarith [s.force]))
  have room : 2*(R*ρ) ≤ 1/2 := s.room.trans (by norm_num)
  refine Jacobian.comparison ?_ ?_ a (by positivity) (by positivity) (s.room.trans (by norm_num))
  · exact Jacobian.matrix_bound loc (rawMark l M) h.le
      (fun i => (c.source i).trans (by nlinarith)) (joins (half_bound h.le l M)
      (fun i => (st.1.unshifted i).trans room))
  exact Jacobian.matrix_bound loc (rawMark l M) h.le m (joins (half_bound h.le l M)
    (fun i => (st.1.shifted i).trans room))

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
