import JetRealMark
/-!
# The direct Gaussian principal part cannot see an imaginary constant
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Degrees
variable {k : ℤ} (s : PairStep k) {n : ℕ}
    {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)}

namespace Inherited.Resolution
open YMCS.Curvature.Jet
variable {a : Inherited s} (v : Resolution a)

theorem real_base (re : ∀ i U V, (s.φ i U).im = (s.φ i V).im) :
    v.directBase.im = 0 := by
  have e (i : Fin 2) (X) :
      conj (quadField v.probes v.P BoundMarks.tag (factors s) v.spare i X) =
        quadField v.probes v.P BoundMarks.tag (factors s) v.spare i X := by
    rw [← Response.Y_two]
    apply Complex.ext
    · simp
    rw [Complex.conj_im,v.real_probe s re i 1 X,neg_zero]
  have f : conj v.directBase = v.directBase := by
    unfold directBase YMCS.Curvature.Jet.covariance
    simp only [map_mul,map_sub,Complex.conj_ofReal,← integral_conj,e]
  have t := congrArg Complex.im f
  rw [Complex.conj_im] at t
  exact neg_eq_self.mp t

#print axioms real_base
end Inherited.Resolution
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
