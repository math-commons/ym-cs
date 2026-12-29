import SerialStep
/-!
# Separate fixed segment constants from the level dependent starting mesh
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

structure Bounds where
  rate : ℝ
  radius : ℝ
  cost : ℝ
  cap : ℝ
  pt : 0 < rate
  pr : 0 < radius
  nn : 0 ≤ cost
  pos : 0 < cap

def bounds (P : Plan l 1) (B : Book) (cap : ℝ) (hc : 0 < cap) : Bounds :=
  ⟨B.log.r,min B.log.ρ ((min P.y B.pure.y)/2),max B.log.K B.frame,cap,
    B.log.rate,lt_min B.log.pos (half_pos (lt_min P.core.width B.pure.analytic)),
    le_max_of_le_left B.log.nn,hc⟩

def Bounds.merge (U V : Bounds) : Bounds :=
  ⟨min U.rate V.rate,min U.radius V.radius,max U.cost V.cost,min U.cap V.cap,
    lt_min U.pt V.pt,lt_min U.pr V.pr,le_max_of_le_left U.nn,lt_min U.pos V.pos⟩

structure Within (U : Bounds) (t J ρ δ : ℝ) : Prop where
  rate : t ≤ U.rate
  radius : ρ ≤ U.radius
  cost : U.cost ≤ J
  cap : δ ≤ U.cap

variable {U V : Bounds}

lemma Within.left (z : Within (U.merge V) t J ρ δ) : Within U t J ρ δ :=
  ⟨(le_min_iff.mp z.rate).1,(le_min_iff.mp z.radius).1,(max_le_iff.mp z.cost).1,
    (le_min_iff.mp z.cap).1⟩

lemma Within.right (z : Within (U.merge V) t J ρ δ) : Within V t J ρ δ :=
  ⟨(le_min_iff.mp z.rate).2,(le_min_iff.mp z.radius).2,(max_le_iff.mp z.cost).2,
    (le_min_iff.mp z.cap).2⟩

theorem Within.fits {cap : ℝ} {hc : 0 < cap}
    (w : Within (bounds P B cap hc) t J ρ δ) : FitsBook P t J ρ B :=
  ⟨w.rate,(le_min_iff.mp w.radius).1,(max_le_iff.mp w.cost).1,(max_le_iff.mp w.cost).2,
    (le_min_iff.mp w.radius).2.trans_lt (half_lt_self (lt_min P.core.width B.pure.analytic))⟩

def Starts (k : ℕ) (x : Record) :=
  0 < x.coupling ∧ x.law = Laws.start x.shape x.coupling k

theorem start (P : Plan l 1) (g : 0 < α) :
    ∃ B, ∀ {k : ℕ} {x : Record} {h : ℝ}, Starts k x → At P g B h k 0 x := by
  obtain ⟨w,ready⟩ := initial l 1 g.le
  obtain ⟨v,init⟩ := joint_origin
  refine ⟨⟨w,v,0,le_rfl⟩,?_⟩
  rintro k ⟨M,β,I⟩ h ⟨p,e⟩
  change I = Laws.start M β k at e
  subst I
  refine ⟨_,_,_,ready M β p,?_,Laws.start_regular M β k,fun _ _ _ => rfl,init k M β⟩
  intro C' A' G' path
  unfold Plan.Has at path
  cases path
  exact .rfl

#print axioms Within.fits
#print axioms start

end Serial

end YMCS.Level.PureGuard
