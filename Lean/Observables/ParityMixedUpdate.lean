import ParityMixedGaussian
import ParityMixedField
/-!
# One step for the phase–mark and phase–pair differences
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Retained Torus.WilsonLoop.Marked
variable {D : Frame r X z} (k : Option (Fin 2))

def mixedScale (α : ℝ) (k : Option (Fin 2)) :=
  match k with
  | some _ => α
  | none => α^2

def mixedGap (m : D.Response) (α : ℝ) (k : Option (Fin 2)) (A : D.Tangent) :=
  (jet (D.insertion k) A).im -
    mixedScale α k * (m.mixedField k A - m.mixedField k 0)

theorem mixed_move {E : Frame r X z} (a : D = E) (m : E.Response) (α : ℝ)
    (A : E.Tangent) :
    mixedGap (D:=E) m α k A =
      mixedGap (D:=D) (Frame.transfer a m) α k (Frame.pullTangent a A) := by
  subst E
  rfl

namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ) (A : v.last.Tangent)
variable (m : v.first.Response) (α : ℝ)
local instance mixedMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance mixedBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

def fresh (k : Option (Fin 2)) (A : v.last.Tangent) :=
  let K := (v.edgeOf ht (v.form T)).K
  (jet (v.generated k) A).im -
    mixedScale α k * (m.coupled K k A - m.coupled K k 0)

set_option maxHeartbeats 800000 in
theorem mixed_update (e : m.Quadratic) :
    mixedGap (D:=v.last) (m.advance (v.edgeOf ht (v.form T)).K) α k A =
      mixedGap (D:=v.first) m α k (lowLift v.w.D A) + v.fresh T ht m α k A := by
  let K := (v.edgeOf ht (v.form T)).K
  have a : (m.advance K).mixedField k A - (m.advance K).mixedField k 0 =
      (m.mixedField k (lowLift v.w.D A) - m.mixedField k 0) +
      (m.coupled K k A - m.coupled K k 0) :=
    m.mixed_gaussian k (YMCS.Curvature.Block.Route.lowMap v.w.D) (YMCS.Curvature.Block.Route.highMap (v.form T)) e A
  unfold mixedGap fresh
  rw [v.insertion_step k ht A,Complex.add_im,a]
  dsimp only [K]
  ring

#print axioms mixed_move
#print axioms mixed_update
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
