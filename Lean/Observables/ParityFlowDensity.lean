import ParityFlowMeanBounds
import ParityFlowPair
/-!
# Both density responses use one effective matrix
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open Carry YMCS.Curvature.Scales
variable {p : PairStep.Split a} (q : p.Terms)


def matrixPart :=
  Carry.weight p.bond * meanMoment q.realMean T +
  Carry.weight p.leaf ^ 2 * pairMoment q.realPair T

def higherPart :=
  Carry.weight p.bond * restMean q.realMean +
  Carry.weight p.leaf ^ 2 * quarticAndDrift q.realPair

def densityPrice (p : PairStep.Split a) :=
  Carry.weight p.bond * carryPrice s + Carry.weight p.leaf ^ 2 * layerPrice s

lemma pair_reality (p : PairStep.Split a) :
    ∀ i U V, ((s.other (p.ref.fixed 0) (p.ref.fixed 1)).φ i U).im =
      ((s.other (p.ref.fixed 0) (p.ref.fixed 1)).φ i V).im := by
  intro i
  fin_cases i
  · exact p.ref.real 0
  exact p.ref.real 1

theorem density_split : q.density = matrixPart T q + higherPart q := by
  have t := mean_identity q.realMean T (fun _ => p.real)
  have u := pair_identity q.realPair T (pair_reality p)
  rw [PairStep.Split.Terms.density,t,u,matrixPart,higherPart,pow_two,add_add_add_comm,
    ← mul_add,← mul_add]
  rfl

lemma sizes : |matrixPart T q| ≤ densityPrice p ∧ |higherPart q| ≤ densityPrice p := by
  obtain ⟨a,b⟩ := mean_bounds q.realMean T (fun _ => p.real)
  obtain ⟨c,d⟩ := pair_bounds q.realPair T (pair_reality p)
  have w := weight_pos p.carry.pos
  have bound {x y : ℝ} (m : |x| ≤ carryPrice s) (t : |y| ≤ layerPrice s) :
      |Carry.weight p.bond * x + Carry.weight p.leaf ^ 2 * y| ≤ densityPrice p := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos w,abs_of_nonneg (sq_nonneg (Carry.weight p.leaf))]
    exact add_le_add (mul_le_mul_of_nonneg_left m w.le)
      (mul_le_mul_of_nonneg_left t (sq_nonneg _))
  exact ⟨bound a c,bound b d⟩

#print axioms density_split
#print axioms sizes
end YMCS.Torus.ParityClover.Flow
end
