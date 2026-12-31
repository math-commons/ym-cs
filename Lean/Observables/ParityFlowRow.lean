import ParityFlowAngle
import ParityFlowColour
/-!
# All-scale weighted row bounds for the effective phase and its measurement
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


variable (i : Free s.l s.M)

theorem phase_row :
    (∑ j, |scalar s T i j| * matrixWeight s i j) ≤ 2*v.P.C*(v.P.t/v.P.r)^2 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  have m := pin_row (vacuumInput v) v.P (vacuumBase s)
    (fun a => (vacuumInput v).p a = 2 ∧ (vacuumInput v).d a = 2)
    (D:=2) (fun _ h => h.1.ge) (matrixWeight s) weight_nn (spatial v)
    i 0 0 (by norm_num : |(1:ℝ)| ≤ 1) row
    (fun j => second_sum _ v.P _ (BoundMarks.vacuum_bound s.p.s₂ b) row (i,0) (j,0))
  simp only [scalar,pinEntry,probe v T _ _ (by norm_num : |(1:ℝ)| ≤ 1),
    probe v T _ _ (by norm_num : |(-1:ℝ)| ≤ 1)]
  simp only [Complex.sub_im] at m
  exact m

lemma difference (j : Free s.l s.M) :
    estimateEntry s T (i,0) (j,0) - scalar s T i j =
    (16 * (Bare.noise v i j (1/2)).im - (Bare.noise v i j 1).im)/3 := by
  have u (r : ℝ) (hr : |r| ≤ 1) :=
    estimate_error v T _ (probe_pulse (i,0) (j,0) hr)
      ((pair_small _ _).trans (by norm_num : 2 ≤ 1048576))
  rw [estimateEntry,scalar,pinEntry,probe v T _ _ (by norm_num : |(1:ℝ)| ≤ 1),
    probe v T _ _ (by norm_num : |(-1:ℝ)| ≤ 1)]
  simp only [Bare.noise,Complex.sub_im,one_smul]
  have p := u 1 (by norm_num)
  have q := u (-1) (by norm_num)
  unfold residualAt Sparse.half at p q
  linarith only [p,q]

theorem error_row :
    (∑ j, |estimateEntry s T (i,0) (j,0) - scalar s T i j| * matrixWeight s i j) ≤
      34/3 * v.P.C * (v.P.t/v.P.r)^4 := by
  calc
    _ ≤ ∑ j, (16 * (|(Bare.noise v i j (1/2)).im| * matrixWeight s i j) +
          |(Bare.noise v i j 1).im| * matrixWeight s i j)/3 := by
      refine sum_le_sum fun j _ => ?_
      rw [difference v T i j,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 3)) (weight_nn i j)).trans_eq ?_
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]
      ring
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib,← mul_sum]
      linarith only [noise_row v i (by norm_num : |(1/2:ℝ)| ≤ 1),
        noise_row v i (by norm_num : |(1:ℝ)| ≤ 1)]

include v in
theorem bounds (i : Free s.l s.M) :
    s.output * (∑ j, |scalar s T i j| * matrixWeight s i j) ≤
      2/(24*s.p.ε)^2 ∧
    s.output^2 * (∑ j, |estimateEntry s T (i,0) (j,0) - scalar s T i j| *
        matrixWeight s i j) ≤ (34/3)/(24*s.p.ε)^4 := by
  have p := output_pos s
  have k := phase_row v T i
  have m := error_row v T i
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


#print axioms phase_row
#print axioms error_row
#print axioms bounds
end YMCS.Torus.ParityClover.Flow
end
