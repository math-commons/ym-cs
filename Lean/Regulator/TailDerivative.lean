import TailCells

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

variable {U : Joint l M} {a : ℝ}


def cornerEdge (l : ℕ+) (x : Site M) : Edge l M := (Cells.start l x,0)
lemma corner_injection : Function.Injective (cornerEdge (M := M) l) := by
  intro x y e
  have t := congrArg (fun i : Edge l M => parent l M i.1) e
  simpa only [cornerEdge,parent_start] using t

def dot (U : Joint l M) (i : Slot l M) := SeriesGradient.marked U (Sum.inl i)

theorem dot_price (k : 0 ≤ K) (c : jointPays (add_nonneg h.le h.le) K U) :
    Rows loc (marks l M) h.le (highShell l r * K) (dot U) := by
  have e := shell_cost _ (corner_injection (M := M) (l := l)) h U k c
  intro i
  have f := marked_price (.inl i) U (marks l M) h.le (Slice.corner l M)
  simp only [marks,Sum.elim_inl] at f
  exact f.trans (e i)

def extra (a : ℝ) (U : Joint l M) (i : Slot l M) := a • combine W (dot U) i
def factor (l : ℕ+) (r a D : ℝ) := |a| * (3 * D * highShell l r)

theorem extra_price (a : ℝ) (e : r ≤ α)
    (g : Moment (anchor l M) (inverse W) α D) (k : 0 ≤ K)
    (c : jointPays (add_nonneg h.le h.le) K U) :
    Rows loc (marks l M) h.le (factor l r a D * K) (extra W a U) := by
  have f := price W h.le _ e g (mul_nonneg (shell_pos l h).le k) (dot_price h k c)
  intro i
  rw [extra,scaleCost,factor,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (f i) (abs_nonneg _)

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
