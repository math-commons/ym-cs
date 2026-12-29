import LoopTimePhase
/-!
# Extending the Wilson phase extraction to a unit disk of complex amplitudes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

lemma inner_bound {v z : ℂ} (a : ‖v‖ ≤ 1) (b : ‖z‖ = 1) :
    0 ≤ radiusFactor v z ∧ radiusFactor v z ≤ 4 := by
  have e := Complex.abs_re_le_norm (conj z*v)
  rw [norm_mul,Complex.norm_conj,b,one_mul] at e
  unfold radiusFactor
  constructor <;> linarith only [(abs_le.mp (e.trans a)).1,(abs_le.mp (e.trans a)).2]

-- Same circle polynomial as Ribbon.phase_bound with the radial inequality weakened.
theorem disk_control (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (h : ∀ x, ‖u x‖ ≤ 1) (S : Finset (Place N)) :
    Controlled β k ((Real.exp c * 4)^S.card) (WilsonLoop.Time.Ribbon.polynomial β u S 0) := by
  intro L
  let F := pairing β k L
  change ‖(F ∘ WilsonLoop.Time.Ribbon.polynomial β u S) 0‖ ≤ _
  refine disk (F.differentiable.comp (WilsonLoop.Time.Ribbon.analytic _ _ _)) fun z hz => ?_
  have a : Continuous (faceWeight β u z) := by
    unfold faceWeight radiusFactor
    fun_prop
  have y (x : ℝ) : 0 ≤ faceWeight β u z x :=
    mul_nonneg (Real.exp_pos _).le (inner_bound (h x) hz).1
  have e (x : ℝ) (_ : 0 ≤ x) : faceWeight β u z x ≤ 4 * Real.exp (β/2*x) := by
    rw [faceWeight,mul_comm]
    exact mul_le_mul_of_nonneg_right (inner_bound (h x) hz).2 (Real.exp_pos _).le
  have v := envelope d p b w (by norm_num : (0:ℝ)<4) a y e L (unitSources N) S
  let g := fun U => Layer.eval L U * ↑(∏ e ∈ S, faceWeight β u z (SiteCut.mark true e U))
  have j : F (WilsonLoop.Time.Ribbon.polynomial β u S z) = z^S.card * expectation β k g := by
    rw [show F = pairing β k L from rfl,pairing_apply,← Half.factor_out]
    apply congrArg (expectation _ _)
    funext U
    rw [on_circle _ _ _ hz]
    unfold g
    ring
  rw [Function.comp_apply,j,norm_mul,norm_pow,hz,one_pow,one_mul]
  simpa [unitSources,Sources.eval,g] using v

#print axioms inner_bound
#print axioms disk_control

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
