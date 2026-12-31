import ParitySignAxis
import ParitySignTest
/-!
# A dimension-independent covariance bound for a colour-diagonal phase

Only the absolute row sum of the phase and a pointwise quadratic
supremum norm estimate on its partner enter the right hand side.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
local instance modeMeasure : MeasurableSpace Noise := borel _
local instance modeBorel : BorelSpace Noise := ⟨rfl⟩
variable {K : ι → ι → ℝ} {R B : ℝ} (r : 0 < R) (h : ∀ i, ∑ j, |K i j| ≤ R)
  {f : (PiLp 2 (fun _ : ι => Colour.Triple)) → ℝ} (p : Poly f) (q : QuadraticPart f)
  (bound : ∀ z, |f z| ≤ B * ‖z.ofLp‖^2)

include r h f p q bound in
theorem test_axis (b : 0 ≤ B) (c : Axis) (s : ι → Bool) :
    |crossTerm f (inject c (act K s)) (inject c (sign s))| ≤ 4*B*R := by
  let u := inject c (act K s)
  let v := inject c (sign s)
  have e : ‖u.ofLp‖ ≤ R := (pi_norm_le_iff_of_nonneg r.le).mpr fun i =>
    (inject_norm c (act K s) i).le.trans (bounded h s i)
  have a : ‖(R • v).ofLp‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg r.le).mpr
    intro i
    change ‖R • inject c (sign s) i‖ ≤ _
    rw [norm_smul,inject_norm,sign_abs,mul_one,Real.norm_eq_abs,abs_of_pos r]
  apply cross_test p q u v r
  · refine (bound _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) b)
    exact (norm_add_le u.ofLp (R • v).ofLp).trans (by linarith)
  · refine (bound _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) b)
    exact (norm_sub_le u.ofLp (R • v).ofLp).trans (by linarith)

include r h f p q bound in
theorem covariance_bound (b : 0 ≤ B) :
    |cov (stdGaussian Noise) (phase K) f| ≤ 12*B*R := by
  apply (mul_le_mul_iff_right₀ (count_pos ι)).mp
  have e := cross_sum p q (fun w : Axis × (ι → Bool) => inject w.1 (act K w.2))
    (fun w => inject w.1 (sign w.2)) (phase_eq K)
  rw [← abs_of_pos (count_pos ι),← abs_mul,e,abs_of_pos (count_pos ι)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun w _ => test_axis r h p q bound b w.1 w.2)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,show Fintype.card Axis = 3 by decide,nsmul_eq_mul]
  unfold count
  push_cast
  ring

#print axioms test_axis
#print axioms covariance_bound
end Signs
end YMCS.Curvature.Block.Matching
end
