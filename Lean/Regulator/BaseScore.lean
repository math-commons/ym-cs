import TrialDerivative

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



/-- An identity involving only the polynomial reference problem. -/
def ScoreAt :=
  ∃ g : Slot l M → ℂ, (∀ i, HasDerivAt (fun t => lowAt P u (bump x i t)) (g i) 0) ∧
    ∀ i, evaluateReal (P.force i) (argument u x) =
      (x i:ℂ) + (4*P.coefficient) • ∑ j, basis W i j • g j

def LocalScore := ∀ᶠ z in 𝓝 (0 : (AngleSlot M → ℝ) × (Slot l M → ℝ)),
  ScoreAt W P z.1 z.2

lemma extra_real (c : ℝ) (hu : Box u) (hx : Box x) (i : Slot l M) :
    evaluateReal (extra W c U i) (argument u x) =
      c • ∑ j, basis W i j • highDot U u x j := by
  rw [eval_eq _ _ (box_arg u x hu hx),extra_read]
  rfl

lemma cancel (c : ℝ) (g d : Slot l M → ℂ)
    (f : ∀ j, g j + (1/4:ℝ) • d j = 0) (i : Slot l M) :
    (4*c) • ∑ j, basis W i j • g j = -(c • ∑ j, basis W i j • d j) := by
  rw [smul_sum,smul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [eq_neg_of_add_eq_zero_left (f j),smul_neg,smul_neg,smul_comm (basis W i j),
    smul_smul,show 4*c*(1/4) = c by ring]

theorem full_equation (hu : Box u) (hx : Box x) (a : ScoreAt W P u x)
    (b : ∀ i, ∀ d, HasDerivAt (fun t => combinedAt P U u (bump x i t)) d 0 → d = 0) :
    ∀ i, evaluateReal ((P.force + extra W P.coefficient U) i) (argument u x) = (x i:ℂ) := by
  obtain ⟨g,q,y⟩ := a
  have f (j) : g j + (1/4:ℝ) • highDot U u x j = 0 :=
    b j _ ((q j).add (high_deriv U u x hu hx j))
  intro i
  rw [Pi.add_apply,sum_read (box_arg u x hu hx),extra_real W U u x _ hu hx,y i,
    cancel W _ _ _ f]
  abel

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
