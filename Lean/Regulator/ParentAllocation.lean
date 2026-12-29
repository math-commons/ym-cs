import RepresentCentre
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

variable {m Λ D₁ q J₀ : ℝ}

namespace Retained
open Conversion YMCS.Ward
variable {s₀ : ℝ} (hs : 0 ≤ s₀)
variable (F : Site (fine l M) → OutputSeries M)

def collect (l : ℕ+) (F : Site (fine l M) → OutputSeries M) : AnalyticHistory.Family M :=
  fun y => ∑ x : Site (fine l M) with parent l M x = y, F x

lemma project (x : Site (fine l M)) :
    cost (w (fineMark M) hs {locate (parent l M x)}) (F x) ≤
    cost (w (TwoFields.corners l M) hs {locate x}) (F x) := by
  have e : ∀ j, cost (w (fineMark M) hs {projectPoint l (TwoFields.corners l M j)})
      (variableRow j) ≤ 1 := by
    intro j
    have y : projectPoint l (TwoFields.corners l M j) = fineMark M j := by
      change locate (parent l M (start l _)) = _
      rw [parent_start]
      rfl
    rw [y,variableRow,atomCost]
    simp [w,Finsupp.support_single]
  have b := move (fineMark M) hs (TwoFields.corners l M) hs {locate x} (projectPoint l)
    (F x) variableRow (fun _ _ => mul_le_mul_of_nonneg_left (parent_lip l _ _) hs) e
  rw [Set.image_singleton,AbsoluteComposition.identity] at b
  exact b

theorem collect_price (p : 0 ≤ D) (a : ∀ x,
    cost (w (TwoFields.corners l M) h.le {locate x}) (F x) ≤ D) :
    AnalyticHistory.fits h (collect l F) ((l.val:ℝ)^3 * D) := by
  intro y
  let U := univ.filter (fun x => parent l M x = y)
  have e (x) (b : x ∈ U) : cost (weights h M y) (F x) ≤ D := by
    rw [← (mem_filter.mp b).2]
    exact (project h.le F x).trans (a x)
  refine (sumCost _ _ _).trans ((sum_le_sum e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cube l y) p

lemma collect_sum (v : InputValue M) :
    AnalyticHistory.total (collect l F) v = ∑ x, evaluate v (F x) := by
  simp only [AnalyticHistory.total,collect,map_sum,sum_fiberwise]

end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
