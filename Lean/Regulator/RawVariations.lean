import ClassicalCriterion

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

def direction (η ρ : ℝ) (k : Slot l M) := (η*ρ) • pulse k.1 k.2

lemma high_bump (t : ℝ) :
    highField B η ρ u (bump x k t) = highField B η ρ u x + t • direction η ρ k := by
  rw [highField,vector_bump,smul_add,smul_comm (η*ρ) t,← add_assoc]
  rfl

lemma along :
    HasDerivAt (fun t => highField B η ρ u (bump x k t)) (direction η ρ k) 0 := by
  simp_rw [high_bump]
  exact (ray_linear _).const_add _

variable (a : ContDiffAt ℝ ω (energy l M β τ A) (view B ρ η u x))

include a in
lemma first :
    HasDerivAt (fun t => (trial B ρ η u (bump x k t) : ℂ))
      (↑((ρ^2)⁻¹ * (score (energy l M β τ A) (view B ρ η u x) (direction η ρ k)))) 0 := by
  have f : HasFDerivAt (fun y => energy l M β τ A (atField ρ u,y))
      (score (energy l M β τ A) (view B ρ η u x)) (highField B η ρ u (bump x k 0)) := by
    rw [high_bump,zero_smul,add_zero]
    exact ((Stationary.fiber a).differentiableAt (by simp)).hasFDerivAt
  have d := f.comp_hasDerivAt 0 (along B u x k)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (d.const_mul (ρ^2)⁻¹)

include a in
lemma second_score :
    HasDerivAt (fun t => score (energy l M β τ A) (view B ρ η u (bump x j t)) (direction η ρ k))
      (block (energy l M β τ A) (view B ρ η u x) (direction η ρ j) (direction η ρ k)) 0 := by
  have g : HasFDerivAt (fderiv ℝ (fun y => energy l M β τ A (atField ρ u,y)))
      (block (energy l M β τ A) (view B ρ η u x)) (highField B η ρ u (bump x j 0)) := by
    rw [high_bump,zero_smul,add_zero,← Stationary.vertical a]
    have w : ContDiffAt ℝ ω (fderiv ℝ (fun y => energy l M β τ A (atField ρ u,y)))
        (highField B η ρ u x) := (Stationary.fiber a).fderiv_right (by simp)
    exact (w.differentiableAt (by simp)).hasFDerivAt
  have d := g.comp_hasDerivAt 0 (along B u x j)
  simpa only [map_zero,add_zero] using!
    d.clm_apply (hasDerivAt_const (0:ℝ) (direction η ρ k))

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
