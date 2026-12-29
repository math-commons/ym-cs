import HaarDensity
/-!
# Exact tree prices for each terminal shape in the five and eight box tests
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

lemma volume (g : Grid D θ k l.val) (v : Standard Q) (q : Q R) :
    Forest.count (site g.scheme R 0) = (Level.height D θ k:ℝ)^3 * FiveBox.vol R := by
  have y := volume_box g.scheme v q 0
  rw [Schedule.count,pow_zero,mul_one] at y
  exact y

lemma floor_eq (g : Grid D θ k l.val) (v : Standard Q) (q : Q R)
    (e : AtMesh g.scheme R 0 x) (u b : ℝ) :
    floorLog x.shape u 0 b (√x.coupling) = chargeOn D θ (FiveBox.vol R) (-u) 1 (-b) k := by
  rw [floorLog,e.1,e.2,volume g v q,terminal_eq g,chargeOn]
  ring

lemma roof_eq (g : Grid D θ k l.val) (v : Standard Q) (q : Q R)
    (e : AtMesh g.scheme R 0 x) (u b : ℝ) :
    roofLog x.shape u b (√x.coupling) = chargeOn D θ (FiveBox.vol R) u (-2) b k := by
  have node : (Fintype.card (Forest.Node x.shape):ℝ) = Forest.count x.shape - 1 :=
    by linarith only [Forest.count_node x.shape]
  rw [roofLog,node,e.1,e.2,volume g v q,terminal_eq g,chargeOn]
  ring

lemma width (g : Grid D θ k l.val) (e : AtMesh g.scheme R 0 x) :
    Forest.Wide x.shape := by
  rw [e.1]
  exact tall_site g.scheme.many _ _

lemma central (D θ : ℝ) : price D θ (FiveBox.vol big) = 24 * (D / θ)^3 := by
  have eq : FiveBox.vol big = 8 := by norm_num [FiveBox.vol,big]
  rw [price,eq]
  ring

#print axioms floor_eq
#print axioms roof_eq
#print axioms central

end HaarCost

end YMCS.Level.PureGuard
