import LoopMarkedReadBond
/-!
# A uniform initial price for the physical link in either orientation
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
open LatticePaths ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
open scoped YMCS.AbsoluteSeries
variable {N N' : Shape} {γ μ : ℝ}
    {Y : Type} [PseudoMetricSpace Y] [Finite Y] (p : AngleSlot N → Y)
    (hr : 0 ≤ μ) (o : Y) (g : 0 ≤ γ)
    (x₀ : Site N') (d : Dir) (a c : Color)

def identityRow (e : Site N × Axis) (i : Axis) : Series (AngleSlot N) :=
  atom (Finsupp.single (e,i) 1) 1

lemma identity_cost (e : Site N × Axis) (i : Axis) (hr : 0 ≤ μ) :
    cost (w (locate ∘ AnalyticHistory.tail) hr {locate e.1}) (identityRow e i) = 1 := by
  rw [identityRow,atomCost]
  simp [w,AnalyticHistory.tail]

lemma original :
    ReadsBond (Chart.word t b (bond x₀ d)) x₀ d (identityRow (edge x₀ d)) := by
  filter_upwards [boxes] with z hz
  refine ⟨z,hz,rfl,fun j => ?_⟩
  rw [identityRow,ev_eq _ (rc_unit hz),read_atom,Occurrence.point,mul_one]

namespace ColourPath

def startSite (C : Contour N) (i : Fin C.word.length) :=
  (pieces C.point C.word i).base

def direction (C : Contour N) (i : Fin C.word.length) := C.word.get i

def bases (C : Contour N) (i : Fin C.word.length) :=
  (edge (startSite C i) (direction C i)).1

include hb in
theorem initial_price (l : ℕ+) (hr : 0 ≤ μ) (C : Contour N) (ht : 0 ≤ t) :
    MatrixPrice l hr (bases C) (cells t b C) (Real.exp (2*t) - 1) := by
  intro i a c
  let x := startSite C i
  let d := direction C i
  have u (j : Axis) := (identity_cost (edge x d) j (angleRate l hr)).le
  exact (ReadsBond.price hb _ (angleRate l hr) _ zero_le_one x d a c
    (original x d) u ht u).trans (mul_one _).le

#print axioms initial_price
end ColourPath
#print axioms identity_cost
#print axioms original
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

