import ParityWilsonLocal
/-!
# The quadratic phase contribution in terms of one colour block

The new matrix depends on the physical chart and the Wilson
determinant. Its entries require only two free coordinates at a
time. The normalization and the conditioned measure are unchanged.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open YMCS.Curvature.Jet.Response

def colourForm (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  ∑ i, ∑ b : Axis, ∑ j, X i b * X j b * scalarEntry s T i j

include v in
theorem colour_read (bare : s.laws = Laws.start _ s.β 1)
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    wilsonKernel s T X = colourForm s T X := by
  rw [matrix_read v T X bare h,formAt,colourForm]
  simp only [Pin,Fintype.sum_prod_type,colours,mul_ite,mul_zero,sum_ite_eq',mem_univ,
    ite_true,readPin]

def matrixCumulant :=
  let y := lead v.probes v.P BoundMarks.tag (Resolution.factors s) v.spare
  third (gaussian (Free s.l s.M ⊕ Fin 2) v.P)
    (fun Y => colourForm s T (BoundMarks.highClip v.P Y)) (y 0) (y 1)

theorem matrix_cumulant (bare : s.laws = Laws.start _ s.β 1) :
    phaseCumulant v T = matrixCumulant v T := by
  have e : clippedPhase v T = (fun Y => colourForm s T (BoundMarks.highClip v.P Y)) := by
    funext Y
    exact colour_read v T _ bare (BoundMarks.highClip_mem v.P Y)
  dsimp only [phaseCumulant,matrixCumulant]
  rw [e]

#print axioms colour_read
#print axioms matrix_cumulant
end YMCS.Torus.ParityClover.Bare
end
