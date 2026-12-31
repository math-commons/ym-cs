import ParityJointPair
import ParityThirdLaw
/-!
# Direct and inherited density insertions in physical coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0)
open Bare Response
variable {a : PairStep.Inherited s} (v : Resolution a)

lemma lead_pair (i : Fin 2) :
    (fun Y => s.w i * lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare i Y) =
      (fun Y => evenPart s T (s.φ i) (BoundMarks.highClip v.P Y)) := by
  funext Y
  rw [evenPart,← mark_measurement T v i,Resolution.markQuad,Complex.re_ofReal_mul]
  rfl

lemma lead_bond :
    (fun Y => a.w 0 * lead v.mixed v.P BoundMarks.tag (Resolution.jointFactors a) v.spare 0 Y) =
      (fun Y => evenPart s T (a.field 0) (BoundMarks.highClip v.P Y)) := by
  funext Y
  rw [evenPart,← bond_read T v,Resolution.bondQuad,Complex.re_ofReal_mul]
  rfl

theorem density_pair :
    s.weight * pairMoment v T = third (cutLaw s) (law_colourForm s T)
      (evenPart s T (s.φ 0)) (evenPart s T (s.φ 1)) := by
  dsimp only [pairMoment]
  rw [PairStep.weight,← third_scale,lead_pair T v 0,lead_pair T v 1]
  exact drop_third v 2 (law_colourForm s T)
    (evenPart s T (s.φ 0)) (evenPart s T (s.φ 1))

theorem density_bond :
    a.w 0 * meanMoment v T =
      cov (cutLaw s) (law_colourForm s T) (evenPart s T (a.field 0)) := by
  dsimp only [meanMoment]
  rw [← cov_right,lead_bond T v]
  exact drop_cov v 1 (law_colourForm s T) (evenPart s T (a.field 0))

variable {p : PairStep.Split a} (q : p.Terms)

set_option maxHeartbeats 900000 in
theorem physical_density :
    matrixPart T q = cov (cutLaw s) (law_colourForm s T) (evenPart s T p.prior) +
      third (cutLaw s) (law_colourForm s T)
        (evenPart s T (p.ref.g 0)) (evenPart s T (p.ref.g 1)) := by
  rw [matrixPart,sq]
  apply congrArg₂ (· + ·)
  · exact density_bond T q.realMean
  exact density_pair (s := s.other (p.ref.fixed 0) (p.ref.fixed 1)) T q.realPair

#print axioms density_pair
#print axioms density_bond
#print axioms physical_density
end YMCS.Torus.ParityClover.Flow
end
