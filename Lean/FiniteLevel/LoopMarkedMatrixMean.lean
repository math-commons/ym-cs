import LoopMarkedMatrixPrice
/-!
# Scalar cost at any prescribed angular matrix with the true high tangent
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
variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)
variable (q₀ : Fin n → Point (fine l M) 1)
    {Z : Series (Var M n)}
    (whole : Whole (includeLow _ _) (tagged L (Fin n)) (∑ j, F j)
      s E t b ε δ G Z)
include src row hb W rep q₀ whole in

theorem marked_on (i : Fin n) {φ : Modes l M → ℂ} (hc : Continuous φ)
    (bd : ∀ X, ‖φ X‖ ≤ 2) (match₀ : ∀ X ∈ Gibbs.box (Free l M) (δ/ε),
      probe W ε (ψ i) X = φ X) :
    entry (degree M i) Z =
      response (δ/ε) (signedPacket W G ε (δ/ε)) φ := by
  let H (z : ℝ) (h : |z| ≤ 1) : Here E (includeLow (AngleSlot M) (Fin n)) t b :=
    ⟨point M (pulse i z), point_disk M (pulse_disk i (by simpa using h)), 0,
      by simpa using hb.le, by intro; simp [point,includeLow], W⟩
  have v : partition (δ/ε) (signedPacket W G ε (δ/ε)) ≠ 0 := (whole.2 (H 0 (by simp))).1
  refine pulse_log _ _ _ _ whole.1 v hc bd ?_
  intro z hz
  rw [← pulse_low]
  refine ((whole.2 (H z hz)).2.2).trans ?_
  apply congrArg (· / partition (δ/ε) (signedPacket W G ε (δ/ε)))
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure T) (radius_positive src)).full] with X hX
  rw [loaded,twist]
  exact congrArg (fun x => signedPacket W G ε (δ/ε) X * Complex.exp x)
    ((tilt_one src row hb W rep q₀ i z hz X hX).trans (congrArg ((z:ℂ) * ·) (match₀ X hX)))


variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable (C : Fin n → Chart (fine l M) t b)
    (a c : Fin n → Color) (U : Fin n → Model l M ε δ)
    (fits : ∀ i, Chart.Fits W (C i) (U i))
variable (un : Whole (includeLow _ _) (tagged L (Fin n)) (∑ i, packed C a c i)
      s E t b ε δ G Z)
    (adm : Slice.Admitted G)

include src row hb W q₀ un mv adm fits in
theorem matrix_error (i : Fin n) :
    ‖entry (degree M i) Z - (factor (δ/ε):ℂ) * (U i).fullLead (a i) (c i)‖ ≤
      fee s δ * ‖(C i).centerSeries‖ * ε^4 := by
  have v := represented C a c row.room.le
  have p := (C i).trace_fits src row hb W (U i) (fits i)
  have h := marked_on src row hb W v q₀ un i ((U i).cell_cont (a i) (c i))
      ((U i).cell_bound (a i) (c i)) (Chart.cell_fits W (C i) (U i) (fits i) _ _)
  obtain ⟨z,x₀,b₀⟩ := Model.scalar src row hb W mv (U i) (C i).centerSeries adm p
  change entry (degree M i) Z = average _ _ (U i).matrix (a i) (c i) at h
  rw [h,x₀,Matrix.smul_apply,Matrix.one_apply,← Model.mean_scale]
  split
  · simpa using b₀
  simp
  exact (norm_nonneg _).trans b₀

#print axioms marked_on
#print axioms matrix_error
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
