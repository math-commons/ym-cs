import FixedFramePair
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


variable {u v a : ℝ}


variable {A₀ : Field M → ℝ}

theorem extend_pair (p : 0 < q) (s : 0 < d) (k : q ≤ u)
    (f : ∀ {N : Shape} {W : Field N}, Small d W → Front W)
    (a : ∀ {N : Shape} {x : Space N}, ‖x‖ < r → Small (d/2) (lift x))
    (c : ∀ {N : Shape} {W : Field N}, Small u W → ‖Vacuum.coord W‖ < r ∧
      lift (Vacuum.coord W) = W)
    (room : q+q ≤ d/2) (reg : OnLinks A₀ d) (m : Matches A₀ q) :
    ReachedBy A₀ q u := by
  rintro g ⟨V,j,b⟩ W h
  let F : Space M → Field M := fun x => rotate g (lift x)
  have L (x : Space M) : FieldAt lift x := at_lift contDiffAt_id
  have R (x : Space M) : FieldAt F x := rotated_regular (L x) _
  have e := c (small_mono j k)
  have l := c h
  have a₁ : AnalyticOnNhd ℝ (A₀ ∘ F) (Metric.ball 0 r) := by
    intro y hy
    exact (along_links reg s f (R y) (small_mono
      (fixed_shift j b (a (by simpa using hy))) (by linarith))).analyticAt
  have a₂ : AnalyticOnNhd ℝ (A₀ ∘ lift) (Metric.ball 0 r) :=
    fun y hy => (reg _ (small_mono (a (by simpa using hy)) (by linarith))).analyticAt
  have eq : A₀ ∘ F =ᶠ[𝓝 (Vacuum.coord V)] A₀ ∘ lift := by
    have v₀ : Small q (lift (Vacuum.coord V)) := by rwa [e.2]
    have v₁ : Small q (F (Vacuum.coord V)) := by simpa only [F,e.2] using b
    filter_upwards [inside p (L _) v₀,inside p (R _) v₁] with y v w
    exact m _ _ v w
  have t₀ := a₁.eqOn_of_preconnected_of_eventuallyEq a₂ (convex_ball _ _).isPreconnected
    (by simpa using e.1 : Vacuum.coord V ∈ Metric.ball 0 r) eq
    (by simpa using l.1 : Vacuum.coord W ∈ Metric.ball 0 r)
  simpa only [F,Function.comp_apply,l.2] using t₀

theorem enlarge (p : 0 < d) :
    ∃ u, 0 < u ∧ ∀ q, 0 < q → q ≤ u →
    ∀ {M : Shape} {A : Field M → ℝ}, OnLinks A d → Matches A q → ReachedBy A q u := by
  obtain ⟨a,b,c⟩ := front_radius
  let y := min a d
  have t₀ : 0 < y := lt_min b p
  obtain ⟨r,h,k⟩ := to_link (half_pos t₀)
  obtain ⟨u,z,f⟩ := from_link h
  refine ⟨min u (y/4),lt_min z (by positivity),?_⟩
  intro q v w M A o m
  obtain ⟨j,t⟩ := le_min_iff.mp w
  have e : OnLinks A y := fun x hx => o x (small_mono hx (min_le_right _ _))
  exact fun g i W hw => extend_pair v t₀ j
    (fun n => c (small_mono n (min_le_left _ _))) k
    (fun h₁ => ⟨(f h₁).1,(f h₁).2.1⟩) (by linarith) e m g i W
      (small_mono hw (min_le_left _ _))

end
end YMCS.Torus.Vacuum.Slice.Continuation
