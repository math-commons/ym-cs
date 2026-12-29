import LoopMarkedJetAggregate
/-!
# Geometric singleton and two-body coefficients of the measured slot jet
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
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
  (d v : Leg (fine l M)) (i j : Fin n) (a c g z : Color)
variable (q₀ : Fin n → Point (fine l M) 1)
include src row hb W rep q₀ mv

lemma linear (h : ψ i = d.element a c)
    (X : Modes l M) (hx : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    piece s ε (point M 1) (root L F i) 1 X = d.tangentAt W ε X a c := by
  refine (Ray.through s ε _ _ X (point_disk M (ones n))
    (high_unit src.source X hx) 1 ?_).2
  refine (Leg.linear_limit mv W d a c X).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with y hy
  rw [root_value src row hb W rep (ones n) q₀ i _ (Ray.ball_scale X hx (by simpa using hy)),
    h,Leg.element_unit,sub_zero,Pi.one_apply,one_mul,pow_one]

lemma quadratic (h : ψ i = d.centered)
    (X : Modes l M) (hx : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    piece s ε (point M 1) (root L F i) 1 X = 0 ∧
      piece s ε (point M 1) (root L F i) 2 X = d.second W ε X := by
  apply Ray.through_two s ε _ _ X (point_disk M (ones n)) (high_unit src.source X hx)
  refine (Leg.second_limit mv W d X).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with y hy
  rw [root_value src row hb W rep (ones n) q₀ i _ (Ray.ball_scale X hx (by simpa using hy)),
    h,Leg.center_unit,sub_zero,Pi.one_apply,one_mul]

theorem physical_single (h : ψ i = d.centered) :
    single (root L F) s ε δ (point M 1) O i = d.traceLead W ε δ := by
  rw [← Leg.second_mean mv W d (radius_positive src)]
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure T) (radius_positive src)).full] with X hx
  obtain ⟨u,p⟩ := quadratic src row hb W rep mv d i q₀ h X hx
  rw [u,p,mul_zero,add_zero]

theorem physical_pair (h : ψ i = d.element a c) (k : ψ j = v.element g z) :
    coupling (root L F) s ε δ (point M 1) i j = d.tensorLead W v ε δ a c g z := by
  refine Eq.trans ?_ ((Leg.leg_jet mv W d).integrated (Leg.leg_jet mv W v) (radius_positive src) a c g z)
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure T) (radius_positive src)).full] with X hx
  rw [linear src row hb W rep mv d i a c q₀ h X hx,linear src row hb W rep mv v j g z q₀ k X hx]
  rfl

#print axioms linear
#print axioms quadratic
#print axioms physical_single
#print axioms physical_pair
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
