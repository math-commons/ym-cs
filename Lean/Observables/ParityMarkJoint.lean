import ParityMarkClover
import ParityClipLaw
import ParityWilsonCumulant
/-!
# The Wilson and clover cumulant on exactly the first high Gaussian
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M)
open Response
variable {r : PairStep.Inherited s} (v : Resolution r)
    {a β d : ℝ} {m : ℕ+} {q : Fin 2 → Site (fine s.l s.M)} {e : Fin 2 → Label}

lemma mark_lead (i : Fin 2) {x : Site (fine s.l s.M)} {b : Label}
    (f : s.φ i = field a β 1 m d b x) :
    (fun Z => s.w i * lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare i Z) =
    fun Z => multiplier a β d * Clover.leading (highInput v Z) x b := by
  funext Z
  have h := congrArg Complex.re (mark_physical v i f Z)
  simpa only [Resolution.markQuad,Complex.re_ofReal_mul,Complex.ofReal_re,lead] using h

def highCumulant (v : Resolution r) (q : Fin 2 → Site (fine s.l s.M))
    (e : Fin 2 → Label) :=
  let A := highField (pairCore v)
  third (gaussian (Free s.l s.M) v.P)
    (fun X => Wilson.quadratic _ (A X))
    (fun X => Clover.leading (A X) (q 0) (e 0))
    (fun X => Clover.leading (A X) (q 1) (e 1))

theorem weighted_high (bare : s.laws = Laws.start _ s.β 1)
    (f : ∀ i, s.φ i = field a β 1 m d (e i) (q i)) :
    s.weight * phaseCumulant v T = multiplier a β d ^ 2 * highCumulant v q e := by
  have w : clippedPhase v T = fun Z => Wilson.quadratic _ (highInput v Z) := by
    rw [← clipped_eq v T bare,clipped_eq v (pairCore v) bare]
    funext Z
    exact kernel_quadratic (pairCore v) _
  dsimp only [phaseCumulant,highCumulant]
  rw [PairStep.weight,← third_scale,mark_lead v 0 (f 0),mark_lead v 1 (f 1),w,
    third_scale,← sq]
  congr 1
  exact clip_third v.P (fun X => Wilson.quadratic _ (highField (pairCore v) X))
    (fun X => Clover.leading (highField (pairCore v) X) (q 0) (e 0))
    (fun X => Clover.leading (highField (pairCore v) X) (q 1) (e 1))

#print axioms mark_lead
#print axioms weighted_high
end YMCS.Torus.ParityClover.Bare
end
