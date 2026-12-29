import LoopMarkedClosure
import LoopAlgebra
/-!
# Decomposing any torus contour, including a winding one, into single-edge chart tests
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open scoped YMCS.AbsoluteSeries
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {N : Shape} (C : Fin n → Chart N t b) (a c : Fin n → Color)
    (hb₁ : b ≤ 1) {v : AngleSlot N → ℝ} (hv : ‖v‖ ≤ b)
namespace ColourPath
open LatticePaths

def pieces (x : Site N) (p : List Dir) (i : Fin p.length) : Leg N where
  base := (links (1 : Field N)).endAt x (p.take i.val)
  path := [p.get i]

def cells (t b : ℝ) (C : Contour N) : Fin C.word.length → Chart N t b :=
  Chart.word t b ∘ pieces C.point C.word

lemma next_leg (x : Site N) (d : Dir) (p : List Dir) (i : Fin p.length) :
    pieces x (d :: p) i.succ =
    pieces ((links (1 : Field N)).endAt x [d]) p i := by
  unfold pieces
  simp only [Fin.val_succ,List.take_succ_cons]
  rw [show d :: p.take i.val = [d] ++ p.take i.val from rfl,Contour.endpoint]
  rfl

lemma pieces_along (x : Site N) (p : List Dir) (Y : Field N) :
    (List.ofFn (fun i => ((pieces x p i).hol Y).val)).prod = ((links Y).along x p).val := by
  induction p generalizing x with
  | nil => simp [Links.along]
  | cons d p ih =>
    have e : (pieces x (d :: p) 0).hol Y = (links Y).along x [d] := by
      simp [pieces,Leg.hol,Links.endAt]
    rw [List.ofFn_succ,List.prod_cons,e]
    simp_rw [next_leg]
    rw [ih]
    exact congrArg Subtype.val ((links Y).join x [d] p).symm

theorem cells_loop (C : Contour N) (Y : Field N) :
    loop (cells t b C) Y = C.value Y := by
  unfold loop
  exact congrArg (fun D : Block => D.trace/2) (pieces_along C.point C.word Y)

theorem cells_rotate (C : Contour N) (i : Fin C.word.length) : (cells t b C i).Rotates :=
  Chart.word_rotates _

#print axioms next_leg
#print axioms pieces_along
#print axioms cells_loop
#print axioms cells_rotate
end ColourPath
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

