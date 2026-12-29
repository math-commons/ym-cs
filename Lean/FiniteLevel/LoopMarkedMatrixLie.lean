import LoopMarkedMatrixStep
/-!
# The actual matrix derivative of a unitary chart is an su(2) row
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
open scoped Matrix
variable {ι : Type} {U : (ι → T) → SU} {V : (ι → T) →ₗ[ℝ] Block}

lemma jet_skew {g : ℝ → SU} {v : Block} (h : Jet (fun z => (g z).val) v) :
    vᴴ = -v := by
  ext i j
  have f := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (h.2 j i)
  exact f.unique ((Prediction.inverse h).2 i j)

lemma jet_recovers {g : ℝ → SU} {v : Block} (h : Jet (fun z => (g z).val) v) :
    Colour.lie (Colour.unpack v) = v :=
  Colour.recovered (Prediction.traceless h) (jet_skew h)

def LinearReading (U : (ι → T) → SU) (V : (ι → T) →ₗ[ℝ] Block) : Prop :=
  ∀ X, Jet (fun z : ℝ => (U (z • X)).val) (V X)

variable (h : LinearReading U V)
include h

lemma unpacks (X : ι → T) : Colour.lie (Colour.unpack (V X)) = V X :=
  jet_recovers (g:=fun z => U (z • X)) (h X)

def unpackRow (h : LinearReading U V) : Map ι where
  toFun X := Colour.unpack (V X)
  map_add' X Y := by
    apply Colour.faithful
    rw [Colour.plus,unpacks h,unpacks h,unpacks h,map_add]
  map_smul' x X := by
    apply Colour.faithful
    rw [RingHom.id_apply,Colour.times,unpacks h,unpacks h,map_smul]

#print axioms jet_skew
#print axioms jet_recovers
#print axioms unpacks
#print axioms unpackRow
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
