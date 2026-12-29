import LoopMarkedJetPulse
/-!
# Exact single coefficient of the normalized signed logarithm before inherited activity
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
def probe (W : CoreForm E t 0) (ε : ℝ) (f : Field (fine l M) → ℂ) (X : Modes l M) :=
  f (displaced W ε X) - f 1

include src row hb W rep q₀ in
lemma tilt_one (i : Fin n) (z : ℝ) (hz : |z| ≤ 1)
    (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    increment (tagged L (Fin n)) (highArgument (scaleHigh s) ε X)
      (point M (pulse i z)) (∑ i, F i) =
      (z:ℂ) * probe W ε (ψ i) X := by
  have u := pulse_disk i (z:=(z:ℂ)) (by simpa using hz)
  rw [all_increment src row hb W rep u q₀ X h,sum_eq_single i]
  · simp [probe,pulse]
  · intro j _ hj
    simp [pulse,hj]
  simp

include src row hb W rep q₀ whole in
theorem marked_entry (i : Fin n) (hc : Continuous (probe W ε (ψ i)))
    (bd : ∀ X, ‖probe W ε (ψ i) X‖ ≤ 2) :
    partition (δ/ε) (signedPacket W G ε (δ/ε)) ≠ 0 ∧
    entry (degree M i) Z =
      response (δ/ε) (signedPacket W G ε (δ/ε)) (probe W ε (ψ i)) := by
  let H (z : ℝ) (h : |z| ≤ 1) : Here E (includeLow (AngleSlot M) (Fin n)) t b :=
    ⟨point M (pulse i z), point_disk M (pulse_disk i (by simpa using h)), 0,
      by simpa using hb.le, by intro; simp [point,includeLow], W⟩
  have v : partition (δ/ε) (signedPacket W G ε (δ/ε)) ≠ 0 := (whole.2 (H 0 (by simp))).1
  refine ⟨v, pulse_log _ _ _ _ whole.1 v hc bd ?_⟩
  intro z hz
  rw [← pulse_low]
  refine ((whole.2 (H z hz)).2.2).trans ?_
  apply congrArg (· / partition (δ/ε) (signedPacket W G ε (δ/ε)))
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure T) (radius_positive src)).full] with X hX
  rw [loaded,twist]
  exact congrArg (fun x => signedPacket W G ε (δ/ε) X * Complex.exp x)
    (tilt_one src row hb W rep q₀ i z hz X hX)

#print axioms tilt_one
#print axioms marked_entry
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
