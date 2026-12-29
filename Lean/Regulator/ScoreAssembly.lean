import DifferentiatedOrder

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

/-- The mixed rows are given on a four times larger box. No score is supplied. -/
def assembleScore : Background l M where
  low := P.low
  quad := P.quad
  rest j := dilate (1/4) (U j)
  force := extra W P.coefficient U
  angled := P.angled
  coefficient := P.coefficient

lemma force_order {n : ℕ} (a : ∀ y, Starts (n+1) (U y)) (i : Slot l M) :
    Starts n (extra W c U i) := by
  apply Starts.times
  apply starts_sum
  intro j _
  apply Starts.times
  apply starts_sum
  intro y _
  exact (a y).gradient _

def quadValue (P : Background l M) (x : Slot l M → ℝ) :=
  ∑ y, evaluateReal (fromDegree 2 (P.quad y)) x

def Cancels :=
  ∀ᶠ x : Slot l M → ℝ in 𝓝 0, ∃ g : Slot l M → ℂ,
    (∀ i, HasDerivAt (fun s => quadValue P (bump x i s)) (g i) 0) ∧
    ∀ i, (x i:ℂ) + (4*P.coefficient) • ∑ j, basis W i j • g j = 0

lemma quarter (hu : Box u) (hx : Box x) :
    lowAt (assembleScore W P U) u x =
      (∑ i, evaluateReal (P.low i) u) + quadValue P x +
      SeriesGradient.total U ((1/4:ℝ) • argument u x) := by
  simp only [lowAt,quadValue,assembleScore,SeriesGradient.total]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simpa only [one_smul] using radial_real (by norm_num : (0:ℝ)<1/4)
    (by norm_num) (U j) _ (box_arg u x hu hx) 1

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
