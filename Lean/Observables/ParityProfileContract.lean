import ParityProfileMonomial
import ParityProfileMarks
/-!
# The exact susceptibility pairing of the connected and direct insertions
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


open YMCS.Curvature.Jet.Response

open Contraction Carry

def bondWeight (e : Entry s) := cov (v.law 1) (monomial s v.P 1 e) (prior v)

def pairWeight (e : Entry s) := third (v.law 2) (monomial s v.P 2 e) (mark v 0) (mark v 1)

theorem bond_sum : meanMoment v T = ∑ e, entry s T e * bondWeight v e := by
  letI := v.prob 1
  unfold meanMoment
  rw [linear_form]
  exact mean (v.law 1) (monomial s v.P 1) (entry s T)
    (mono_meas _ _ _) (mono_cap _ _ _) (prior_int v)

theorem pair_sum : pairMoment v T = ∑ e, entry s T e * pairWeight v e := by
  letI := v.prob 2
  unfold pairMoment
  rw [linear_form]
  exact Contraction.pair (v.law 2) (monomial s v.P 2) (entry s T)
    (mono_meas _ _ _) (mono_cap _ _ _) (mark_int v 0) (mark_int v 1) (product_int v)

variable {p : PairStep.Split a} (q : p.Terms)

/-- Coefficients of the two phase insertions. They involve only
the real test fields and the Gaussian law. -/
def susceptibility (e : Entry s) :=
  Carry.weight p.bond * bondWeight q.realMean e +
    Carry.weight p.leaf ^ 2 * pairWeight q.realPair e

def applyMatrix (K : Free s.l s.M → Free s.l s.M → ℝ) :=
  ∑ e : Entry s, K e.1 e.2.2 * susceptibility q e

theorem contraction : matrixPart T q = applyMatrix q (scalar s T) := by
  rw [matrixPart,bond_sum,pair_sum,mul_sum,mul_sum]
  change (∑ e : Entry s, Carry.weight p.bond * (entry s T e * bondWeight q.realMean e)) +
    (∑ e : Entry s, Carry.weight p.leaf ^ 2 * (entry s T e * pairWeight q.realPair e)) = _
  rw [← sum_add_distrib]
  unfold applyMatrix
  refine sum_congr rfl fun e _ => ?_
  change _ = entry s T e * (Carry.weight p.bond * bondWeight q.realMean e +
    Carry.weight p.leaf ^ 2 * pairWeight q.realPair e)
  ring

#print axioms bond_sum
#print axioms pair_sum
#print axioms contraction
end YMCS.Torus.ParityClover.Flow
end
