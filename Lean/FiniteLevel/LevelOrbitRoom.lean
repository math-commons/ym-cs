import LevelOrbitBranch
/-!
# A connected angular chart and its translates by a fixed gauge
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
structure Margin (r q d : ℝ) : Prop where
  pos : 0 < r
  away : 8*r ≤ d
  inside : Inside q (d/2)
  back : ∀ {M : Shape} {U : Field M}, Small r U →
    ‖Vacuum.coord U‖ ≤ q ∧ lift (Vacuum.coord U) = U

theorem margins (hd : 0 < d) : ∃ r q, Margin r q d := by
  obtain ⟨q,hq,u⟩ := inside (half_pos hd)
  obtain ⟨r,hr,f⟩ := from_link hq
  refine ⟨min r (d/8),q,lt_min hr (by positivity),
    by linarith [min_le_right r (d/8)],u,?_⟩
  intro M U h
  have k := f (small_mono h (min_le_left _ _))
  exact ⟨k.1.le,k.2.1⟩

lemma Margin.small (h : Margin r q d) (u : Small r U) : Small d U :=
  small_mono u (by linarith only [h.pos,h.away])

lemma Margin.turn (h : Margin r q d) (u : Small r U) (v : Small (3*r) (rotate g U))
    (z : Small (d/2) V) : Small d (rotate g V) := by
  intro e
  refine (op.triangle _ (rotate g U e) _).trans_lt ?_
  rw [frame_d]
  have w : op.d (V e) (U e) ≤ op.d (V e) 1 + op.d (U e) 1 := by
    simpa only [deq,dist_comm 1 (U e)] using op.triangle (V e) 1 (U e)
  linarith only [w,z e,u e,v e,h.away]

theorem Margin.increment (margin : Margin r q d) (live : Live I F d) (inv : Slice.Admitted I.a)
    (w : Small r W) (gw : Small (3*r) (rotate g W)) (u : Small r U) (v : Small r V) :
    F (rotate g U) - F (rotate g V) = F U - F V := by
  let S := Metric.closedBall (0 : Space M) q
  have con : IsPreconnected S := (convex_closedBall _ _).isPreconnected
  have s (x : Space M) (hx : x ∈ S) : Small (d/2) (lift x) :=
    margin.inside (by simpa [S,Metric.mem_closedBall] using hx)
  have c : Continuous (fun x : Space M => rotate g (lift x)) := by
    exact continuous_pi fun e =>
      (continuous_const.mul ((continuous_apply e).comp cont_lift)).mul continuous_const
  have y (x : Space M) (hx : x ∈ S) : Small d (rotate g (lift x)) :=
    margin.turn w gw (s x hx)
  have z (x : Space M) (hx : x ∈ S) : Small d (lift x) :=
    small_mono (s x hx) (by linarith only [margin.pos,margin.away])
  let D (x : Space M) := F (rotate g (lift x)) - F (lift x)
  have cd : ContinuousOn D S := (live.2.2.comp c.continuousOn y).sub
    (live.2.2.comp cont_lift.continuousOn z)
  have j {T : Field M} (ht : Small r T) : Vacuum.coord T ∈ S := by
    simpa [S,Metric.mem_closedBall] using (margin.back ht).1
  have eq := unique con cd (fun x hx => live.period inv (z x hx) (y x hx)) (j u) (j v)
  unfold D at eq
  rw [(margin.back u).2,(margin.back v).2] at eq
  linarith only [eq]

#print axioms margins
#print axioms Margin.increment

end Orbit

end YMCS.Level.PureGuard
