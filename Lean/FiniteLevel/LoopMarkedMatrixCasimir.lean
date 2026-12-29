import LoopMarkedMatrixMean
/-!
# Unitary probe tangent and aggregate Casimir row in the chosen frame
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
variable (C : Fin n → Chart (fine l M) t b)
    (a c : Fin n → Color) (U : Fin n → Model l M ε δ)
    (fits : ∀ i, Chart.Fits W (C i) (U i))
variable (q₀ : Fin n → Point (fine l M) 1)
    {σ y : ℝ} (hσ : 0 ≤ σ)
    (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n)) {Z : Series (Var M n)}
    (hn : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      (packed C a c) (labels _) (labels _) anchor H₁ y s E t b ε δ O Z)
def fullPair (U : Fin n → Model l M ε δ) (a c : Fin n → Color) (i j : Fin n) :=
  ((ε^2 * pairing (U i).p (U j).p : ℝ) : ℂ) * casimir (a i) (c i) (a j) (c j)

include src row W hb fits q₀

lemma matrix_linear (i : Fin n) (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    piece s ε (point M 1) (root L (packed C a c) i) 1 X = (U i).tangent X (a i) (c i) := by
  refine (Ray.through s ε _ _ X (point_disk M (ones n))
    (high_unit src.source X h) 1 ?_).2
  refine ((U i).first (a i) (c i) X).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz
  have p := Ray.ball_scale X h (by simpa using hz : |z| ≤ 1)
  rw [root_value src row hb W (represented C a c row.room.le) (ones n) q₀ i _ p,
    Pi.one_apply,one_mul,pow_one]
  exact congrArg (· / (z:ℂ)) ((Chart.cell_fits W (C i) (U i) (fits i) (a i) (c i) _ p).symm)

theorem matrix_coupling (i j : Fin n) :
    coupling (root L (packed C a c)) s ε δ (point M 1) i j =
      (factor (δ/ε):ℂ) * fullPair U a c i j := by
  have p := (U i).linear.integrated (U j).linear (radius_positive src) (a i) (c i) (a j) (c j)
  refine Eq.trans ?_ (p.trans ?_)
  · apply integral_congr_ae
    filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure T) (radius_positive src)).full] with X hX
    rw [matrix_linear src row hb W C a c U fits q₀ i X hX,
      matrix_linear src row hb W C a c U fits q₀ j X hX]
    rfl
  unfold fullPair
  push_cast
  ring

include hn in
theorem matrix_clipped (i : Fin n) :
    ∑ j ∈ univ.erase i, (outgoing (outSite q₀) hσ (anchor i)).val (double M i j) *
      ‖entry (double M i j) Z - (factor (δ/ε) : ℂ) * fullPair U a c i j‖ ≤
      inheritedPrice hσ (inSite q₀) (packed C a c) (labels _) anchor H₁ y s ε δ i := by
  have f := represented C a c row.room.le
  refine choose_some _ _ _ _ _ _ (aggregate src row hb W f q₀ hσ anchor H₁ hn i) ?_
  intro j hj
  rw [predicted,if_neg hj,matrix_coupling src row hb W C a c U fits q₀]
  rfl

#print axioms matrix_linear
#print axioms matrix_coupling
#print axioms matrix_clipped
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
