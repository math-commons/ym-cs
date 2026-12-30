import WSignalFamily
/-!
# Oriented current along the underlying lattice word
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Signal
open YMCS.Curvature.Block
open LatticePaths ColourPath
variable {N : Shape} (X : Fields N) (y : Site N) (j k : Axis) (a b : ℕ)

def endAt (y : Site N) (p : List Dir) := (links (1:Field N)).endAt y p

def path (X : Fields N) (y : Site N) (p : List Dir) :=
  ∑ i : Fin p.length, directed X (ColourPath.pieces y p i).base (p.get i)

lemma path_current (C : Contour N) :
    current (Panel.single C) X = path X C.point C.word := current_eq (Panel.single C) X

lemma path_cons (d : Dir) (p : List Dir) :
    path X y (d :: p) = directed X y d + path X (endAt y [d]) p := by
  change (∑ i : Fin (p.length+1), directed X (ColourPath.pieces y (d::p) i).base ((d::p).get i)) = _
  rw [Fin.sum_univ_succ]
  have e : (ColourPath.pieces y (d :: p) 0).base = y := by simp [ColourPath.pieces,Links.endAt]
  simp only [e,ColourPath.next_leg]
  rfl

lemma path_append (p q : List Dir) :
    path X y (p++q) = path X y p + path X (endAt y p) q := by
  induction p generalizing y with
  | nil =>
    rw [show path X y [] = 0 by simp [path],show endAt y [] = y by simp [endAt,Links.endAt],zero_add]
    rfl
  | cons d p ih =>
    rw [List.cons_append,path_cons,path_cons,ih,add_assoc]
    have t : endAt (endAt y [d]) p = endAt y (d :: p) := by
      unfold endAt
      rw [← Contour.endpoint]
      rfl
    rw [t]

#print axioms path_current
#print axioms path_cons
#print axioms path_append
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
