import LoopMarkedBundlePush
/-!
# Conversion of the physical conditional partition into the retained cut kernel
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
open scoped YMCS.AbsoluteSeries
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {R K T : Series (Var (fine l M) n)} {Z Y : Series (Var M n)}
    (C : Fin n → Chart (fine l M) t b) (a c : Fin n → Color)
open Comparison.Window
variable {v : AngleSlot M → ℝ} (B : CoreForm E t v)
    {W₀ : Comparison.Window l M} {G₁ : Field (fine l M) → ℂ}

theorem kernel_cut (u : Comparison.Identifies W₀ B ε (δ/ε))
    (he : 0 < ε) (hp : 0 < δ/ε) (adm : Slice.Admitted G) :
    W₀.cut.applyK (heat τ ε) G (expPoint t v) =
      partition (δ/ε) (signedPacket B G ε (δ/ε)) := by
  rw [absolute_raw B u he hp adm,← integral_const_mul]
  rfl

def Displays {N : Shape} (t b : ℝ) (G G₁ : Field N → ℂ)
    (F : Series (Fin n) →L[ℝ] ℂ) (R : Series (Var N n)) : Prop :=
  Slice.Admitted G ∧ Slice.Admitted G₁ ∧ ∀ v : AngleSlot N → ℝ, ‖v‖ ≤ b →
    G₁ (expPoint t v) = G (expPoint t v) * F (seriesAt R (rc v))

variable {F : Series (Fin n) →L[ℝ] ℂ}
include row in
theorem Displays.packet (z : Displays t b G G₁ F T) (hv : ‖v‖ ≤ b)
    (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    signedPacket B G₁ ε (δ/ε) X =
    signedPacket B G ε (δ/ε) X * F (seriesAt T (angleAt L v s ε X)) := by
  obtain ⟨y,hy,⟨g,p⟩,r⟩ := angular_orbit L v B row.reads hv X hX
  have e := z.2.2 y hy
  rw [p,z.1.inv,z.2.1.inv] at e
  rw [r]
  unfold signedPacket ratioWeight
  dsimp only
  rw [e]
  ring

#print axioms kernel_cut
#print axioms Displays.packet
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

