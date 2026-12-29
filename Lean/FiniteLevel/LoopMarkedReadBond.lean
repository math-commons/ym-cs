import LoopMarkedOnly
/-!
# Recovering weighted matrix costs from the stationary link rows alone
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
variable {C : Chart N t b} {S : Axis → Series (AngleSlot N)}
    (h : ReadsBond C x₀ d S) (u : ∀ i, cost (w p hr {o}) (S i) ≤ 1)
include hb h u

lemma ReadsBond.source :
    C.source a c = subst ((bond x₀ d).minus t a c) (atEdge (edge x₀ d) S) := by
  apply YMCS.Degrees.germ_ext
  filter_upwards [h,Metric.closedBall_mem_nhds (0 : AngleSlot N → ℝ) hb] with z hz hm hz₁
  obtain ⟨r,j,k,v⟩ := hz
  let e := edge x₀ d
  let r' := atEdge e (fun i => r (e,i))
  have g : ‖z‖ ≤ b := by simpa using hm
  have d₁ := rc_unit hz₁
  have g' := atEdge_box e r j
  have m : ‖r'‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => g' j)
  refine (C.entry_read a c z g hz₁).trans ?_
  refine Eq.trans ?_ (read_substitution (fun i => (boundNorm _ _).trans
    (atEdge_unit p hr o S e u i)) d₁ (rc_unit g') (atEdge_read S e d₁ r v) _).symm
  have q : C.value (expPoint t z) = (bond x₀ d).hol (expPoint t r') :=
    k.trans (same_bond x₀ d _ _ (fun i => by simp [r',atEdge,e]))
  rw [Chart.entryValue,q]
  exact ((bond x₀ d).minus_read t a c r' m g').symm

include g in
theorem ReadsBond.price (ht : 0 ≤ t) (small : ∀ i, cost (w p hr {o}) (S i) ≤ γ) :
    cost (w p hr {o}) (C.source a c) ≤ (Real.exp (2*t) - 1) * γ := by
  have f (i : AngleSlot N') : cost (w p hr {o}) (atEdge (edge x₀ d) S i) ≤ γ := by
    rw [atEdge]
    split
    · exact small _
    rw [zeroCost]; exact g
  rw [ReadsBond.source hb p hr o x₀ d a c h u]
  refine (local_price p hr o g (bond_off x₀ d a c) _ (atEdge_unit p hr o S _ u) f).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by simpa [Leg.price,bond] using (bond x₀ d).minus_price ht a c) g

#print axioms ReadsBond.source
#print axioms ReadsBond.price
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

