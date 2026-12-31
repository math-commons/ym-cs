import ParityWilsonForm
/-!
# Uniform matrix estimates in physical units at the first step

The constants depend only on the fixed cutoff. After multiplying
the kernel by the output inverse coupling, the measurement error
is of order the inverse of that coupling in weighted row norm.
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


open YMCS.Vertices YMCS.Marked.Rows

lemma uniform_power (P : Parameters) (p : Spare P) (d : ℕ) (hd : d ≠ 0) :
    P.C * (P.t/P.r)^d ≤ (P.t/(24*P.δ))^d := by
  have r := P.rp
  have δ := P.tp.trans_le P.td
  have t := P.tp
  have c := zero_le_one.trans P.hc
  have h : 24 * (P.C*P.δ) ≤ P.r := by
    have e := p.ball
    field_simp at e
    linarith
  refine (mul_le_mul_of_nonneg_right (le_self_pow₀ P.hc hd)
    (by positivity : 0 ≤ (P.t/P.r)^d)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  linarith

include v in
theorem uniform_matrix (bare : s.laws = Laws.start _ s.β 1) (i : Free s.l s.M) :
    s.output * (∑ j, |scalarEntry s T i j| * matrixWeight s i j) ≤
      2/(24*s.p.ε)^2 ∧
    s.output^2 * (∑ j, |measuredEntry s T (i,0) (j,0) - scalarEntry s T i j| *
        matrixWeight s i j) ≤ (34/3)/(24*s.p.ε)^4 := by
  have p := output_pos s
  have k := kernel_row v T i bare
  have m := measured_row v T i bare
  rw [mul_assoc] at k m
  have t := k.trans (mul_le_mul_of_nonneg_left (uniform_power v.P v.spare 2 (by decide))
    (by norm_num : (0:ℝ) ≤ 2))
  have u := m.trans (mul_le_mul_of_nonneg_left (uniform_power v.P v.spare 4 (by decide))
    (by norm_num : (0:ℝ) ≤ 34/3))
  rw [v.temp,v.width,div_pow] at t u
  constructor
  · refine (mul_le_mul_of_nonneg_left t p.le).trans_eq ?_
    rw [mul_left_comm,← mul_div_assoc,s.scale,mul_one_div]
  refine (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← mul_div_assoc,show s.ε^4 = (s.ε^2)^2 by ring,
    ← mul_pow,s.scale,one_pow,mul_one_div]

#print axioms uniform_matrix
end YMCS.Torus.ParityClover.Bare
end
