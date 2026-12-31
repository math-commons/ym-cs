import ParityProfileAmplitude
/-!
# Integrating the measured phase against the connected and direct responses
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

variable {h : ℝ}

def sample (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (h : ℝ) (i j : Free s.l s.M) :=
  trial (angle s T) (probeAt (i,0) (j,0) 1) h - trial (angle s T) (probeAt (i,0) (j,0) (-1)) h

include v in
lemma sample_error (b : |h| ≤ 1) (n : h ≠ 0) (i j : Free s.l s.M) :
    |sample s T h i j - scalar s T i j| ≤ 4*h^2 := by
  have d (x : ℝ) (hx : |x| ≤ 1) := angle_sample v T _ (probe_pulse (i,0) (j,0) hx)
    (pair_small _ _) b n
  rw [sample,scalar,pinEntry,probe v T _ _ (by norm_num : |(1:ℝ)| ≤ 1),
    probe v T _ _ (by norm_num : |(-1:ℝ)| ≤ 1),abs_le]
  constructor <;> linarith only [abs_le.mp (d 1 (by norm_num)),abs_le.mp (d (-1) (by norm_num))]

variable {p : PairStep.Split a} (q : p.Terms)

def mass := ∑ e : Entry s, |susceptibility q e|

include v in
theorem integrated (b : |h| ≤ 1) (n : h ≠ 0) :
    |applyMatrix q (sample s T h) - matrixPart T q| ≤ 4*h^2*mass q := by
  rw [contraction,applyMatrix,applyMatrix,mass,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (sample_error v T b n _ _) (abs_nonneg _)

#print axioms sample_error
#print axioms integrated
end YMCS.Torus.ParityClover.Flow
end
