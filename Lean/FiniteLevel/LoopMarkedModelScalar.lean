import LoopMarkedModelTrace
/-!
# The signed scalar projection priced by the actual interpolated angular series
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
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
open scoped Matrix.Norms.Operator
namespace Model
variable (U : Model l M ε δ) (R₁ : Series (AngleSlot (fine l M)))

def ReadsTrace (s : Scale l m H) (L : JointLift l M)
    (U : Model l M ε δ) (R₁ : Series (AngleSlot (fine l M))) :=
  ∀ X ∈ Gibbs.box (Free l M) (δ/ε), BoundMarks.value s ε X 0 (subst R₁ L) = U.trace X

include src in
lemma trace_test (h : ReadsTrace s L U R₁) :
    ScalarTest s ε δ (subst R₁ L) U.trace U.coefficient := by
  refine ⟨U.trace_bound,U.trace_cont,fun X hx => ⟨h X hx,?_⟩⟩
  apply Ray.through_two s ε 0 _ X (by intro i; simp) (high_unit src.source X hx)
  refine (U.second X).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz
  rw [h _ (Ray.ball_scale X hx (by simpa using hz))]

lemma signed_trace {r : ℝ} {B : Modes l M → ℂ} (nz : partition r B ≠ 0) :
    (average r B U.matrix).trace / 2 = response r B U.trace := by
  have hd : Integrable B (product (Free l M) r) := by
    by_contra bad
    exact nz (integral_undef bad)
  have hv : Integrable (TiltProduct.law (product (Free l M) r) B) (product (Free l M) r) :=
    hd.div_const _
  have h (i : Color) : Integrable
      (fun X => TiltProduct.law (product (Free l M) r) B X * U.matrix X i i)
      (product (Free l M) r) :=
    hv.mul_bdd (U.cell_cont i i).aestronglyMeasurable
      (Eventually.of_forall (U.cell_bound i i))
  rw [Matrix.trace_fin_two]
  change ((∫ X, TiltProduct.law (product (Free l M) r) B X * U.matrix X 0 0
      ∂product (Free l M) r) + (∫ X, TiltProduct.law (product (Free l M) r) B X *
       U.matrix X 1 1 ∂product (Free l M) r)) / 2 = _
  rw [← integral_add (h 0) (h 1),← integral_div,response]
  apply integral_congr_ae
  filter_upwards with X
  change (_ + _) / 2 = TiltProduct.law (product (Free l M) r) B X * _
  simp only [matrix,Matrix.sub_apply,Matrix.one_apply_eq,trace,Matrix.trace_fin_two]
  ring

include src row W hb mv in
theorem scalar (adm : Slice.Admitted G) (h : ReadsTrace s L U R₁) :
    let B := signedPacket W G ε (δ/ε)
    ∃ z : ℂ, average (δ/ε) B U.matrix = z • (1:Block) ∧
      ‖z - U.meanLead‖ ≤ fee s δ * ‖R₁‖ * ε^4 := by
  obtain ⟨nz,k⟩ := (trace_test src U R₁ h).raw W src.source row.reads hb
  refine ⟨response (δ/ε) (signedPacket W G ε (δ/ε)) U.trace,?_,?_⟩
  · rw [← signed_trace U nz]
    exact signed_scalar mv adm src.source W (covariant_center U.turns)
  rw [← U.trace_main (radius_positive src)]
  exact k.trans_eq (by unfold fee; ring)

#print axioms trace_test
#print axioms signed_trace
#print axioms scalar
end Model
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
