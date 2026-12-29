import ObservedLaw

/-!
# Recovering total variation after removing an arbitrary complex factor

The comparison density on each grid can have a different normalization.
Small relative errors of the unnormalized densities are paid for twice,
first on the integral and then on the normalized output.
-/

set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Cells Comparison Real

variable {M N : Shape} {l : ℕ+} {k : ℤ} {n j : ℕ} {F τ a V : ℝ}

variable {x δ D : ℝ} {I J I' J' : Laws M}

def unitDensity (I : Laws M) := I.trace⁻¹ • asDensity I

lemma subtract_scale (z : ℂ) (I J : Laws M) :
    ‖z • asDensity I - z • asDensity J‖ = ‖z‖ * (I.sub J).mass := by
  rw [← smul_sub,← sub_density,norm_smul]
  rw [density_mass]

lemma recover_scale {c : ℂ}
    (i : I.trace ≠ 0) (j : J.trace ≠ 0)
    (h : ‖unitDensity I - c • unitDensity J‖ ≤ δ + δ*‖c‖)
    (u : 0 ≤ δ) (v : δ ≤ 1/4) (y : ‖unitDensity J‖ ≤ D) :
    ‖unitDensity I - unitDensity J‖ ≤ 3*δ + 3*δ*D := by
  have g : ‖1-c‖ ≤ ‖unitDensity I - c • unitDensity J‖ := by
    have a := mass_pairing I J I.trace⁻¹ (c*J.trace⁻¹)
    rwa [inv_mul_cancel₀ i,mul_assoc,inv_mul_cancel₀ j,mul_one,mul_smul] at a
  have e := g.trans h
  have l : ‖c‖ ≤ 2 := by
    have a := norm_sub_norm_le c (1:ℂ)
    rw [norm_one,norm_sub_rev] at a
    linarith only [a,e,v,mul_le_mul_of_nonneg_right v (norm_nonneg c)]
  have b : ‖unitDensity I - c • unitDensity J‖ ≤ 3*δ := by
    linarith only [h,mul_le_mul_of_nonneg_left l u]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c • unitDensity J) _).trans (add_le_add b ?_)
  rw [show c • unitDensity J - unitDensity J = (c-1) • unitDensity J by rw [sub_smul,one_smul],
    norm_smul,norm_sub_rev]
  exact mul_le_mul (g.trans b) y (norm_nonneg _) (by positivity)

structure CapBudget (I J : Laws M) (x : ℝ) : Prop where
  nz : I.trace ≠ 0
  cost : J.mass / ‖I.trace‖ ≤ exp x
  error : (I.sub J).mass / ‖I.trace‖ ≤ 2*exp (-(8*x))

lemma CapBudget.first (w : CapBudget I J x) :
    ‖unitDensity I - I.trace⁻¹ • asDensity J‖ ≤ 2*exp (-(8*x)) := by
  rw [unitDensity,subtract_scale,norm_inv,← div_eq_inv_mul]
  exact w.error

lemma CapBudget.norm (w : CapBudget I J x) (u : 5 ≤ x) :
    ‖unitDensity I‖ ≤ 2*exp x := by
  have e : ‖I.trace⁻¹ • asDensity J‖ ≤ exp x := by
    rw [norm_smul,density_mass,norm_inv,← div_eq_inv_mul]
    exact w.cost
  have b := norm_sub_norm_le (unitDensity I) (I.trace⁻¹ • asDensity J)
  linarith only [b,w.first,e,exp_le_one_iff.mpr (show -(8*x) ≤ 0 by linarith),add_one_le_exp x,u]

lemma CapBudget.change (w : CapBudget I J x) {c : ℂ}
    (t : ‖asDensity J - c • asDensity J'‖ ≤ 3 * exp (-(8*x)) * J.mass) :
    ‖I.trace⁻¹ • asDensity J - I.trace⁻¹ • (c • asDensity J')‖ ≤ 3*exp (-(7*x)) := by
  rw [← smul_sub,norm_smul,norm_inv]
  apply (mul_le_mul_of_nonneg_left t (inv_nonneg.mpr (norm_nonneg _))).trans
  rw [mul_left_comm,← div_eq_inv_mul]
  refine (mul_le_mul_of_nonneg_left w.cost (by positivity)).trans_eq ?_
  rw [mul_assoc,← exp_add]
  ring_nf

theorem CapBudget.compare (w : CapBudget I J x) (w' : CapBudget I' J' x) {c : ℂ}
    (t : ‖asDensity J - c • asDensity J'‖ ≤ 3 * exp (-(8*x)) * J.mass)
    (h : 5 ≤ x) : ‖unitDensity I - unitDensity I'‖ ≤ exp (-x) := by
  let z := I.trace⁻¹ * c * I'.trace
  have e : ‖unitDensity I - z • unitDensity I'‖ ≤
      exp (-(4*x)) + exp (-(4*x))*‖z‖ := by
    have a : ‖unitDensity I - I.trace⁻¹ • (c • asDensity J')‖ ≤ exp (-(4*x)) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (I.trace⁻¹ • asDensity J) _).trans
        ((add_le_add w.first (w.change t)).trans ?_)
      have b : exp (-(8*x)) ≤ exp (-(7*x)) := exp_le_exp.mpr (by linarith)
      have d : 5 * exp (-(7*x)) ≤ exp (-(4*x)) := by
        conv_rhs => rw [show -(4*x) = 3*x + -(7*x) by ring,exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith only [h,add_one_le_exp (3*x)]) (exp_pos _).le
      linarith only [b,d]
    have b : ‖unitDensity I' - I'.trace⁻¹ • asDensity J'‖ ≤ exp (-(4*x)) := by
      refine w'.first.trans ?_
      conv_rhs => rw [show -(4*x) = 4*x + -(8*x) by ring,exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith only [h,add_one_le_exp (4*x)]) (exp_pos _).le
    have u : I.trace⁻¹ • (c • asDensity J') = z • (I'.trace⁻¹ • asDensity J') := by
      rw [← mul_smul,← mul_smul]
      simp only [z,mul_assoc,mul_inv_cancel₀ w'.nz,mul_one]
    rw [u] at a
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a ?_)
    rw [← smul_sub,norm_smul,norm_sub_rev,mul_comm]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  have j : exp (-(4*x)) ≤ 1/4 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith only [h,add_one_le_exp (4*x)]
  refine (recover_scale w.nz w'.nz e (exp_pos _).le j (w'.norm h)).trans ?_
  have a : 9*exp (-(3*x)) ≤ exp (-x) := by
    conv_rhs => rw [show -x = 2*x + -(3*x) by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [h,add_one_le_exp (2*x)]) (exp_pos _).le
  rw [show 3*exp (-(4*x))*(2*exp x) = 6*exp (-(3*x)) by
    rw [show -(3*x) = -(4*x)+x by ring,exp_add]; ring]
  linarith only [a,exp_le_exp.mpr (show -(4*x) ≤ -(3*x) by linarith)]

#print axioms subtract_scale
#print axioms recover_scale
#print axioms CapBudget.first
#print axioms CapBudget.norm
#print axioms CapBudget.change
#print axioms CapBudget.compare

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
