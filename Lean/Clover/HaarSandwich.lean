import HaarBox
/-!
# A two-sided extensive price and a sharp lower comparison from the last correction alone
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}
open Extract
namespace HaarCost
variable {x : Record} {D θ c b E κ u : ℝ} {R : Shape3} {γ : Grid D θ k l.val}

variable {Q : Shape3 → Prop}

theorem sandwich (hd : 0 < D) (hy : 0 < θ) (hs : 0 < s) (he : 0 < ε)
    (v : Standard Q) (q : Q R) (u : ℝ) (hc : 0 < c) (hk : 0 ≤ κ) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (x : Record),
    AtMesh g.scheme R 0 x → 1 ≤ x.coupling → Slice.Admitted x.law.a →
    Forest.LinkBall (cappedWeight s x.law) x.coupling u (κ+2*c^2) →
    vacuumSize x * exp (-slackLog (price D θ (FiveBox.vol R) + ε) k) ≤ capMass s x ∧
    capMass s x ≤ vacuumSize x * exp (-slackLog (price D θ (FiveBox.vol R) - ε) k) := by
  obtain ⟨b,pb⟩ := Forest.prices hc
  filter_upwards [asymptotic hd hy (FiveBox.vol R) u b he] with k p
  intro g x e hb inv law
  have d := width g e
  constructor
  · refine le_trans ?_ (floor_only pb d hb inv hs law.inside)
    rw [floor_eq g v q e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr p.1) (norm_nonneg _)
  refine le_trans (roof_only pb d hb hs hk law) ?_
  rw [roof_eq g v q e]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr p.2) (norm_nonneg _)

theorem last_floor (room : Interior P a h) (hs : 0 < s)
    (hy : 0 < ρ) (sub : h ≤ ρ) (deep : h ≤ P.y/2) (hJ : 0 ≤ J)
    (hb : 1 ≤ x.coupling) (cap : 16 ≤ s*x.coupling)
    (ready : BallReady x.coupling h) (level : (k:ℝ) ≤ x.coupling)
    (old : Charts.Last P ht J ρ h k n x) (inv : Slice.Admitted x.law.a)
    (wide : Forest.Wide x.shape) (f : Forest.Prices c b) :
    0 < vacuumSize x ∧ vacuumSize x *
      exp (floorLog x.shape (ballPrice P ρ J) 0 b (√x.coupling)) ≤ capMass s x := by
  obtain ⟨C,A,G,route,part⟩ := old
  have y := part.real.frames route inv room
  refine ⟨y.positive_tube (V:=1) ⟨1,0,by simpa using room.pos.le,by rw [lift_zero,neutral]⟩,
    floor_only f wide hb inv hs (fun _ near => ?_)⟩
  exact y.floor (action_series room deep route) ready hy sub
    (deep.trans (half_le_self P.core.width.le)) hJ level le_rfl hs cap near

#print axioms sandwich
#print axioms last_floor

end HaarCost

end YMCS.Level.PureGuard
