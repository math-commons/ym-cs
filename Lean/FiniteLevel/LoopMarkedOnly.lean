import LoopMarkedOnePrice
/-!
# The current chart needs only the three angular rows at the original oriented edge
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

def atEdge {X : Type} [Zero X] (e : Site N' × Axis) (S : Axis → X) (i : AngleSlot N') :=
  if i.1 = e then S i.2 else 0

lemma atEdge_unit (S : Axis → Series (AngleSlot N)) (e : Site N' × Axis)
    (u : ∀ i, cost (w p hr {o}) (S i) ≤ 1) (j : AngleSlot N') :
    cost (w p hr {o}) (atEdge e S j) ≤ 1 := by
  rw [atEdge]
  split
  · exact u _
  rw [zeroCost]
  exact zero_le_one

lemma atEdge_read (S : Axis → Series (AngleSlot N)) (e : Site N' × Axis)
    {x : AngleSlot N → ℂ} (hx : disk x) (r : AngleSlot N' → ℝ)
    (g : ∀ i, ev x (S i) = rc r (e,i)) (i : AngleSlot N') :
    ev x (atEdge e S i) = rc (atEdge e (fun j => r (e,j))) i := by
  simp only [atEdge,rc]
  split
  · exact g _
  rw [ev_eq x hx,map_zero,Complex.ofReal_zero]

lemma atEdge_box (e : Site N' × Axis) (r : AngleSlot N' → ℝ)
    (h : ScoreRows.Propagation.Box r) :
    ScoreRows.Propagation.Box (atEdge e (fun j => r (e,j))) := by
  intro i
  rw [atEdge]
  split
  · exact h _
  simp

def ReadsBond (C : Chart N t b) (x : Site N') (d : Dir)
    (S : Axis → Series (AngleSlot N)) : Prop :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot N → ℝ), ∃ r : AngleSlot N' → ℝ,
    ScoreRows.Propagation.Box r ∧ C.value (expPoint t u) = (bond x d).hol (expPoint t r) ∧
    ∀ j, ev (rc u) (S j) = rc r (edge x d,j)

#print axioms atEdge_unit
#print axioms atEdge_read
#print axioms atEdge_box
#print axioms ReadsBond
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

