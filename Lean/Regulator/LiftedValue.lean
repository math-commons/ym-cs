import TrialReadout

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


def tail (G : Dens M) (i : Site M) := fromDegree 5 (G i)
def jet (G : Dens M) (i : Site M) := G i - tail G i

lemma decomposition (G : Dens M) (u : AngleSlot M → ℝ) (hu : Box u) :
    SeriesGradient.total (jet G) u + SeriesGradient.total (tail G) u =
      SeriesGradient.total G u := by
  rw [SeriesGradient.total,SeriesGradient.total,SeriesGradient.total,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_read hu,jet,sub_add_cancel]

def readsAngles (P : Background l M) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
    (v : AngleSlot (fine l M) → ℝ) :=
  ∀ i, evaluateReal (P.angled i) ((1/4:ℝ) • argument u x) = (v i:ℂ)

theorem inherited_read (f : ∀ i, ‖P.angled i‖ ≤ 1) (hu : Box u) (hx : Box x)
    (v : AngleSlot (fine l M) → ℝ) (hv : Box v) (g : readsAngles P u x v) :
    SeriesGradient.total (inherited P.angled G) ((1/4:ℝ) • argument u x) =
      (l.val:ℝ) • SeriesGradient.total (tail G) v := by
  let w := (1/4:ℝ) • argument u x
  have b : Box w := Degrees.inside _ (box_arg u x hu hx) (by norm_num)
  have y (i) : evaluate (unitPoint w b) (P.angled i) = (v i:ℂ) := by
    rw [← eval_eq]; exact g i
  have eq (i) : evaluate (unitPoint w b) (subst (fromDegree 5 (G i)) P.angled) =
      evaluateReal (tail G i) v := by
    rw [← eval_eq]
    exact apply_rows f b hv y _
  change SeriesGradient.total (inherited P.angled G) w = _
  unfold SeriesGradient.total
  simp only [inherited,eval_eq _ _ b,map_smul,map_sum,eq,← smul_sum,sum_fiberwise]

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
