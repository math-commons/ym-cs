import SerialPackage
/-!
# Read a segment estimate on every valid stationary route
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

namespace Serial
variable {α : ℝ} {g : 0 < α} {B : Book} {x : Record}

structure FitsBook (P : Plan l 1) (t J ρ : ℝ) (B : Book) : Prop where
  rate : t ≤ B.log.r
  radius : ρ ≤ B.log.ρ
  price : B.log.K ≤ J
  frame : B.frame ≤ J
  domain : ρ < min P.y B.pure.y

theorem At.read (f : At P g B h k n x) (hy : 0 < ρ) (sub : h ≤ ρ)
    (b : FitsBook P t J ρ B) : Priced P ht J ρ h k n x := by
  intro C A G path
  obtain ⟨C',A',Y,ready,e,_,eq,log⟩ := f
  have pos := (Schur.history (tower_properties (data ready.old).2.1).1).1
  have w : Proxy (le_min P.core.rate.le g.le) B.pure.K B.pure.y x.coupling A A' :=
    ⟨paid_slower (min_le_right _ _) ready.disk,e path⟩
  have v := P.core.disk path
  have z : Proxy (le_min P.core.rate.le g.le) P.L P.y x.coupling A
      (candidate n P.t x.coupling A G) :=
    ⟨paid_slower (min_le_left _ _) v.disk,v.germ⟩
  have read : ∀ u : Space x.shape, ‖u‖ ≤ h → x.law.a (lift u) = Y.a (lift u) := by
    intro u hu
    exact eq _ ⟨1,u,hu,(neutral _).symm⟩ .signed
  obtain ⟨⟨H,c,paid,agree,q⟩,phase⟩ := FirstChart.joint_rows (ht := ht) log pos hy sub
    b.rate b.radius b.price b.frame read
  refine ⟨⟨H,c,paid,agree,fun u hu => ?_⟩,phase⟩
  rw [q _ hu,normalizedAction,normalizedAction,
    share_action P.core.width B.pure.analytic pos z w ((hu.trans sub).trans_lt b.domain)]

theorem Priced.at_link {b : Link P a h s δ p w r d i}
    (f : Priced P ht J ρ h k i (X i)) (e : b.aligned X) :
    Charts.Row b ht J ρ k := by
  rw [e.1] at f
  exact f b.prev

#print axioms At.read
#print axioms Priced.at_link

end Serial

end YMCS.Level.PureGuard
