import LoopMarkedJetMean
/-!
# The ordinary signed singleton is scalar before adding the inherited activity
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
open LatticePaths
variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)
variable (q₀ : Fin n → Point (fine l M) 1)
    {Z : Series (Var M n)}
    (whole : Whole (includeLow _ _) (tagged L (Fin n)) (∑ j, F j)
      s E t b ε δ G Z)
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
  (d v : Leg (fine l M)) (i j : Fin n) (a c g z : Color)
variable (adm : Slice.Admitted G)

include src row hb W rep q₀ whole mv adm

theorem scalar_entry (h : ψ i = d.element a c) :
    ∃ z : ℂ, entry (degree M i) Z = (if a = c then z else 0) ∧
      ‖z - d.traceLead W ε δ‖ ≤ fee s δ * (d.price (rawRadius s δ))^2 * ε^4 := by
  have p : probe W ε (ψ i) = fun X => d.element a c (displaced W ε X) := by
    funext X
    rw [probe,h,Leg.element_unit,sub_zero]
  have h₁ := (marked_entry src row hb W rep q₀ whole i
    (p ▸ ((d.element_cont a c).comp (Leg.moving_cont W ε)))
    (by rw [p]; exact fun _ => d.element_bound a c _)).2
  rw [p] at h₁
  obtain ⟨w,u,g⟩ := Leg.singleton mv adm W src.source hb d
  refine ⟨w,h₁.trans ?_,g⟩
  change (average _ _ (d.centerMatrix W ε)) a c = _
  rw [u,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp

theorem scalar_error (h : ψ i = d.element a c) :
    ‖entry (degree M i) Z - (if a = c then d.traceLead W ε δ else 0)‖ ≤
      fee s δ * (d.price (rawRadius s δ))^2 * ε^4 := by
  obtain ⟨w,u,g⟩ := scalar_entry src row hb W rep q₀ whole mv d i a c adm h
  rw [u]
  split
  · exact g
  rw [sub_zero,norm_zero]
  exact (norm_nonneg _).trans g

#print axioms scalar_entry
#print axioms scalar_error
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
