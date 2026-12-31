import ParityWilsonRow
/-!
# A fourth-order approximation in the exponentially weighted row norm

Two amplitudes of the Wilson determinant suffice. The error bound
has no factor for the number of free links in the lattice.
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


def residualAt (X : Modes s.l s.M) :=
  (evenDefect (vacuumInput v) v.P (vacuumBase s) X).im

lemma measured_rest (bare : s.laws = Laws.start _ s.β 1)
    (h : Sparse.pulse S X) (small : S.card ≤ 1048576) :
    measuredEven s T X = residualAt v X + (evenSource v X).im := by
  rw [measuredEven,observed_eq v T X bare h small,
    observed_eq v T (-X) bare (Sparse.pulse.neg X h) small]
  change _ = (((exponent v X + exponent v (-X))/2 - evenSource v X).im + _)
  simp

lemma amplified (bare : s.laws = Laws.start _ s.β 1)
    (h : Sparse.pulse S X) (small : S.card ≤ 1048576) :
    measuredQuad s T X - (sourceQuad v X).im =
      (16*residualAt v (Sparse.half X) - residualAt v X)/3 := by
  have c := congrArg Complex.im (source_quad v X h)
  simp [Complex.mul_im] at c
  rw [measuredQuad,measured_rest v T _ bare (half_pulse X h) small,measured_rest v T X bare h small]
  linarith

variable (i j : Free s.l s.M)

lemma contrast_read (bare : s.laws = Laws.start _ s.β 1) :
    measuredEntry s T (i,0) (j,0) - scalarEntry s T i j =
    (16 * (noise v i j (1/2)).im - (noise v i j 1).im)/3 := by
  have u (r : ℝ) (hr : |r| ≤ 1) :=
    amplified v T _ bare (probe_pulse (i,0) (j,0) hr)
      ((pair_small _ _).trans (by norm_num : 2 ≤ 1048576))
  rw [measuredEntry,scalarEntry,responseEntry,probe_eq v T _ _ bare (by norm_num : |(1:ℝ)| ≤ 1),
    probe_eq v T _ _ bare (by norm_num : |(-1:ℝ)| ≤ 1)]
  simp only [noise,Complex.sub_im,one_smul]
  have p := u 1 (by norm_num)
  have q := u (-1) (by norm_num)
  unfold residualAt Sparse.half at p q
  linarith only [p,q]

theorem measured_row (bare : s.laws = Laws.start _ s.β 1) :
    (∑ j, |measuredEntry s T (i,0) (j,0) - scalarEntry s T i j| * matrixWeight s i j) ≤
      34/3 * v.P.C * (v.P.t/v.P.r)^4 := by
  calc
    _ ≤ ∑ j, (16 * (|(noise v i j (1/2)).im| * matrixWeight s i j) +
          |(noise v i j 1).im| * matrixWeight s i j)/3 := by
      refine sum_le_sum fun j _ => ?_
      rw [contrast_read v T i j bare,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 3)) (weight_nn i j)).trans_eq ?_
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]
      ring
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib,← mul_sum]
      linarith only [noise_row v i (by norm_num : |(1/2:ℝ)| ≤ 1),
        noise_row v i (by norm_num : |(1:ℝ)| ≤ 1)]

#print axioms contrast_read
#print axioms measured_row
end YMCS.Torus.ParityClover.Bare
end
