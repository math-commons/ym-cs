import LoopTimeFunctional
/-!
# A common complex phase costs only a factor four per marked face
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open Vacuum.Forest LocalDet Near Layer Mirror

def osc (u : C(ℝ,ℂ)) (e : Place N) : Weight N :=
  ⟨fun U => u (SiteCut.mark true e U),u.continuous.comp (mark_cont _ _)⟩

def amp (β : ℝ) (e : Place N) : Weight N :=
  ⟨fun U => (Real.exp (β/2*SiteCut.mark true e U) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_const.mul (mark_cont _ _)).rexp)⟩

def polynomial (β : ℝ) (u : C(ℝ,ℂ)) (S : Finset (Place N)) (z : ℂ) : Weight N :=
  ∏ e ∈ S, amp β e * (osc u e + (2*z) • (1 : Weight N) + z^2 • star (osc u e))

lemma analytic (β : ℝ) (u : C(ℝ,ℂ)) (S : Finset (Place N)) :
    Differentiable ℂ (polynomial β u S) := by
  unfold polynomial
  apply Differentiable.fun_finsetProd
  intro e _
  fun_prop

lemma poly_eval (β : ℝ) (u : C(ℝ,ℂ)) (S : Finset (Place N)) (z : ℂ) (U : Field N) :
    polynomial β u S z U =
      ∏ e ∈ S, (Real.exp (β/2*SiteCut.mark true e U):ℂ) *
        bead (u (SiteCut.mark true e U)) z := by
  simp [polynomial,ContinuousMap.prod_apply,amp,osc,bead]

def faceWeight (β : ℝ) (u : C(ℝ,ℂ)) (z : ℂ) (x : ℝ) :=
  Real.exp (β/2*x) * radiusFactor (u x) z

lemma on_circle (β : ℝ) (u : C(ℝ,ℂ)) (S : Finset (Place N)) {z : ℂ} (h : ‖z‖ = 1)
    (U : Field N) : polynomial β u S z U =
      z^S.card * ↑(∏ e ∈ S, faceWeight β u z (SiteCut.mark true e U)) := by
  rw [poly_eval,Complex.ofReal_prod,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rw [bead_factor _ h,faceWeight,Complex.ofReal_mul]
  ring

variable {D c : ℝ} {u : C(ℝ,ℂ)}

theorem phase_bound (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (h : ∀ x, ‖u x‖ = 1) (S : Finset (Place N)) :
    Controlled β k ((Real.exp c * 4)^S.card) (polynomial β u S 0) := by
  intro L
  let F := pairing β k L
  change ‖(F ∘ polynomial β u S) 0‖ ≤ _
  refine disk (F.differentiable.comp (analytic _ _ _)) fun z hz => ?_
  have a : Continuous (faceWeight β u z) := by
    unfold faceWeight radiusFactor
    fun_prop
  have y (x : ℝ) : 0 ≤ faceWeight β u z x :=
    mul_nonneg (Real.exp_pos _).le (factor_bound (h x) hz).1
  have e (x : ℝ) (_ : 0 ≤ x) : faceWeight β u z x ≤ 4 * Real.exp (β/2*x) := by
    rw [faceWeight,mul_comm]
    exact mul_le_mul_of_nonneg_right (factor_bound (h x) hz).2 (Real.exp_pos _).le
  have v := envelope d p b w (by norm_num : (0:ℝ)<4) a y e L (unitSources N) S
  let g := fun U => Layer.eval L U * ↑(∏ e ∈ S, faceWeight β u z (SiteCut.mark true e U))
  have j : F (polynomial β u S z) = z^S.card * expectation β k g := by
    rw [show F = pairing β k L from rfl,pairing_apply,← Half.factor_out]
    apply congrArg (expectation _ _)
    funext U
    rw [on_circle _ _ _ hz]
    unfold g
    ring
  rw [Function.comp_apply,j,norm_mul,norm_pow,hz,one_pow,one_mul]
  simpa [unitSources,Sources.eval,g] using v

end Ribbon

#print axioms Ribbon.analytic
#print axioms Ribbon.poly_eval
#print axioms Ribbon.on_circle
#print axioms Ribbon.phase_bound

end YMCS.Torus.WilsonLoop.Time
