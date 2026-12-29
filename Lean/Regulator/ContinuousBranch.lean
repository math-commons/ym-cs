import BoundedExtension
import ResizedAction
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

variable {c u : ℝ}

structure LocalChoice (B E : Branch l M β τ A) (q d : ℝ) (hr : 0 ≤ r)
    (σ b t : ℝ) (X : Slot l M → OutputSeries M) : Prop where
  series : ScoreRows.Chart B hr σ b t X
  valid : ∀ V : Field M, Small q V → ‖Vacuum.coord V‖ < σ*b*t
  center : ∀ V, Small q V → E.center V = choose X (σ*b) t V
  pair : Overlap E q d

theorem paste (h : Chosen B q d hr σ b t X)
    (p : 0 < q) (a : 0 < σ*b) (o : 0 < t)
    (e : 0 < u) (fit : σ*b/2 < u/2)
    (small : ∀ {N : Shape} {x : Space N}, ‖x‖ < u → Small c (lift x))
    (pred : safePrediction l c) (hc : Continuous A) :
    ∃ E : Branch l M β τ A, Continuous E.output ∧ LocalChoice B E (q/2) d hr σ b t X := by
  let F (V : Field M) := fill (continued X (σ*b) t (Vacuum.coord V))
  have reg : ∀ V, Small q V → ContinuousAt F V := by
    intro V v
    have k := (h.pair.inside V v).2.2.2.1
    exact (regular_fill _).continuousAt.comp ((continued_regular _ h.positive
      (h.valid V v) (X := X)).continuousAt.comp k)
  obtain ⟨G,g,j,s⟩ := bounded_extension F p e reg
    (fun V v => size_extended h.series a o (h.valid V v) fit)
  have y : (fun V => lift (G V)) =ᶠ[𝓝 1] B.center := by
    refine Filter.EventuallyEq.trans ?_ (chart_agrees h.series h.positive)
    filter_upwards [near_small (half_pos p)] with V v
    exact congrArg lift (s V v)
  let E := replace y
  have z : ∀ V, Small (q/2) V → E.center V = (extended h.series h.positive).center V :=
    fun V v => congrArg lift (s V v)
  exact ⟨E,output_cont E hc (cont_lift.comp g) pred (fun V => small (j V)),h.series,
    fun V v => h.valid V (small_mono v (half_le_self p.le)),z,
    transfer_overlap h.pair (half_pos p) (half_le_self p.le) z⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
