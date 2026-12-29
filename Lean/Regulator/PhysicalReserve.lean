import UniformOffsets
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Comparison Comparison.Window
open scoped Matrix.Norms.L2Operator
variable {E : Branch l M β τ A} {m H α : ℝ} {w : Allowance} {s : Layer t}

def region (M : Shape) (w : Allowance) := Metric.closedBall (1:Field M) (w.q/2)

lemma region_compact (M : Shape) (w : Allowance) : IsCompact (region M w) :=
  Metric.isClosed_closedBall.isCompact

lemma region_nhds (M : Shape) (w : Allowance) : region M w ∈ 𝓝 1 :=
  Metric.closedBall_mem_nhds _ (half_pos w.real)

lemma interior_region {V : Field M} (v : V ∈ region M w) : Small w.q V :=
  (small_iff w.real).mpr ((Metric.mem_closedBall.mp v).trans_lt (half_lt_self w.real))

lemma fits_region {V : Field M} (v : Small (w.q/2) V) : V ∈ region M w :=
  Metric.mem_closedBall.mpr ((small_iff (half_pos w.real)).mp v).le

def Margin (w : Allowance) (K d : ℝ) :=
  K*d ≤ 1 ∧ ∀ {l : ℕ+} {N : Shape} {U : Field (fine l N)},
    Small (w.q/4) U → ∀ Y : Space2 l N, (∀ j, ‖Y j‖ ≤ K*d) →
      Small (w.q/2) (displace l N U Y.ofLp)

lemma choose_margin (w : Allowance) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ≤ δ, Margin w K d := by
  obtain ⟨u,a,f⟩ := move_box (half_pos w.real)
  refine ⟨min 1 (u/2)/K,div_pos (lt_min one_pos (half_pos a)) k,fun d h => ?_⟩
  have e : K*d ≤ min 1 (u/2) := by rw [mul_comm]; exact (le_div_iff₀ k).mp h
  refine ⟨e.trans (min_le_left _ _),?_⟩
  intro l N U b Y z
  rw [show w.q/4 = w.q/2/2 by ring] at b
  exact f b (fun j => (z j).trans_lt ((e.trans (min_le_right _ _)).trans_lt (half_lt_self a)))


end
end YMCS.Torus.Vacuum.Slice.Continuation
