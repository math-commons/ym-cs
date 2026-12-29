import LevelNoiseLaw
/-!
# Right Haar translation realizes the actual kernel with independent mismatch
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Prediction Forest
open scoped ENNReal
namespace Noise
variable {t ρ : ℝ}


abbrev Joint (l : ℕ+) (M : Shape) := Field (fine l M) × Field M

def emit (l : ℕ+) (M : Shape) (z : Joint l M) : Field M :=
  z.2 * Vacuum.predict l M z.1

def drop (l : ℕ+) (M : Shape) (z : Joint l M) : Joint l M :=
  (z.1, z.2 * (Vacuum.predict l M z.1)⁻¹)

lemma emission (l : ℕ+) (M : Shape) : Measurable (emit l M) :=
  measurable_snd.mul ((meas_predict l M).comp measurable_fst)

lemma dropping (l : ℕ+) (M : Shape) : Measurable (drop l M) :=
  measurable_fst.prodMk (measurable_snd.mul ((meas_predict l M).comp measurable_fst).inv)

lemma recover (z : Joint l M) : drop l M (z.1,emit l M z) = z := by
  simp [emit,drop]

lemma restore (z : Joint l M) : emit l M (drop l M z) = z.2 := by
  simp [emit,drop]

theorem draw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (U : Field (fine l M)) (f : Field M → E) :
    (∫ Z, f (emit l M (U,Z)) ∂law M t) =
      ∫ V, kernel l M t U V • f V ∂prior M := by
  letI := right_haar
  rw [read]
  unfold Torus.prior
  rw [← integral_mul_right_eq_self (fun V => kernel l M t U V • f V) (Vacuum.predict l M U)]
  simp only [emit,kernel,mul_inv_cancel_right,pdf]

end Noise

#print axioms Noise.emission
#print axioms Noise.dropping
#print axioms Noise.recover
#print axioms Noise.restore
#print axioms Noise.draw

end YMCS.Level
