import ParityPhaseGrade
/-!
# No winding of the doubled phase on small supports

The very small row parameter leaves ample room for reading off the
argument on all supports of the low vertices. No global choice of
a logarithm of the determinant is needed.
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

theorem pulse_size (h : pulse S X) :
    ‖exponent v X‖ ≤ remainder v.P S 1 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let b := TwoFields.corners s.l s.M
  have row := TwoFields.joint_row s.p.s₂ b v.G v.anchor v.ok.toTuning
  simpa only [exponent,bulk,(TwoFields.input s.p.s₂ b v.G).pos,ite_true] using
    (Sparse.absolute _ v.P _ X h (BoundMarks.vacuum_bound s.p.s₂ b) row 1).2

lemma read_arg {z : ℂ} (b : ‖z‖ ≤ 1) :
    (Complex.exp (2 * (z.im:ℂ) * Complex.I)).arg / 2 = z.im := by
  have e := abs_le.mp ((Complex.abs_im_le_norm _).trans b)
  rw [← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul,Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).mpr]
  · ring
  exact ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩

def observed (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  (measured s T X).arg / 2

theorem observed_eq (bare : s.laws = Laws.start _ s.β 1) (h : pulse S X)
    (small : S.card ≤ 1048576) :
    observed s T X = (exponent v X).im := by
  rw [observed,(measured_eq v T X bare h).2]
  apply read_arg
  refine (pulse_size v X h).trans ?_
  have t := v.P.rp
  have c := v.P.hc
  have a : v.P.C * (v.P.t / v.P.r) ≤ 1/1048576 := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v.P.tu (by linarith)) t.le
      ).trans v.P.tiny
  have z : (S.card:ℝ) ≤ 1048576 := by exact_mod_cast small
  rw [Sparse.remainder,pow_one,mul_assoc]
  exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans (by linarith)

#print axioms observed_eq
end YMCS.Torus.ParityClover.Bare
end
