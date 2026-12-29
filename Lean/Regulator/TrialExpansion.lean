import TrialSecond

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

lemma quad_sum (a : ∀ y, degreePart 2 (P.quad y) = P.quad y) :
    quadValue P x = SeriesGradient.total P.quad x :=
  sum_congr rfl fun y _ => congrArg (fun F => evaluateReal F x) (starts_iff.mp (exact_degree (a y)))

lemma rest_zero (a : ∀ y, degreePart 2 (P.quad y) = P.quad y)
    (b : ∀ y, Starts 3 (P.rest y)) (c : ∀ y, Starts 3 (U y)) :
    combinedAt P U 0 0 = ∑ y, evaluateReal (P.low y) 0 := by
  have w : argument (0 : AngleSlot M → ℝ) (0 : Slot l M → ℝ) = 0 := by
    funext j; cases j <;> simp [argument]
  simp only [combinedAt,lowAt,w,smul_zero,total_origin b,total_origin c,add_zero]
  rw [show (∑ y, evaluateReal (fromDegree 2 (P.quad y)) 0) = (0:ℂ) from
    (quad_sum P 0 a).trans (total_origin fun y => exact_degree (a y)),add_zero]

lemma axial_argument (t : ℝ) :
    argument 0 (t • x) = t • argument (0 : AngleSlot M → ℝ) x := by
  simpa only [smul_zero] using argument_scale (0 : AngleSlot M → ℝ) x t

theorem expansion (hx : Box x) (a : ∀ y, degreePart 2 (P.quad y) = P.quad y)
    (b : ∀ y, Starts 3 (P.rest y)) (c : ∀ y, Starts 3 (U y)) :
    Tendsto (fun t : ℝ => (combinedAt P U 0 (t • x) - combinedAt P U 0 0)/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (quadValue P x)) := by
  have f := box_arg (0 : AngleSlot M → ℝ) x (by intro i; simp) hx
  have g := Degrees.inside _ f (x := 1/4) (by norm_num)
  have k := ((total_error _ f b).add (total_error _ g c)).const_add (quadValue P x)
  rw [add_zero,add_zero] at k
  refine k.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht h
  have ne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have ht₁ : |t| ≤ 1 := by simpa [Real.norm_eq_abs] using
    (le_of_lt (show dist t 0 < 1 from h))
  rw [rest_zero P U a b c,combinedAt,lowAt,axial_argument,smul_comm (1/4:ℝ) t,
    ← show quadValue P (t • x) = (∑ i, evaluateReal (fromDegree 2 (P.quad i)) (t • x)) from rfl,
    quad_sum P (t • x) a,quad_sum P x a,
    total_homogeneous x hx a ht₁]
  field_simp
  ring

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
