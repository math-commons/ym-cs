import ParityProfileSample
import ParityProfileVolume
/-!
# A deterministic price for sampling the integrated matrix term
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

variable (p : PairStep.Split a)

def cellPrice :=
  |Carry.weight p.bond| * (2*(s.p.ε/s.ε*(s.p.ε/s.ε))) +
    (Carry.weight p.leaf)^2 * (6*(s.p.ε/s.ε*(s.p.ε/s.ε)))

def totalPrice := (Fintype.card (Entry s):ℝ)*cellPrice p

variable {p} (q : p.Terms)

theorem cell (e : Entry s) : |susceptibility q e| ≤ cellPrice p := by
  rw [susceptibility]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (Carry.weight p.leaf))]
  have m := price_bond q.realMean e
  have t := price_pair q.realPair e
  rw [extent,q.realMean.width,q.realMean.temp] at m
  rw [extent,q.realPair.width,q.realPair.temp] at t
  exact add_le_add (mul_le_mul_of_nonneg_left m (abs_nonneg _))
    (mul_le_mul_of_nonneg_left t (sq_nonneg _))

theorem mass_bound : mass q ≤ totalPrice p := by
  refine (sum_le_sum fun e _ => cell q e).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,totalPrice]

lemma price_nonneg (p : PairStep.Split a) : 0 ≤ totalPrice p := by
  obtain ⟨y⟩ := p.available
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans (mass_bound y)

include v in
theorem sampled (h : ℝ) (pos : 0 < h) (b : h ≤ 1) :
    |applyMatrix q (sample s T h) - matrixPart T q| ≤ 4*h*totalPrice p := by
  refine (integrated v T q (h:=h) (by rwa [abs_of_pos pos]) pos.ne').trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_of_le_one pos.le b (by decide : (2:ℕ) ≠ 0)) (by norm_num)) (mass_bound q)
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

#print axioms cell
#print axioms mass_bound
#print axioms sampled
end YMCS.Torus.ParityClover.Flow
end
