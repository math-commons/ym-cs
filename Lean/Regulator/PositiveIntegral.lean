import PositiveFold
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

/-- The two positive high integrals on an actual pair of grids.
R relates an entering field on the base to its lift, in the common
patch up to gauge. The positive folded integrand is on the base,
whereas y is the output on independent sheets.
J is the change of the log Jacobian from the two Hessians. -/
structure PositiveStep {M N : Shape} (F : Field M → ℝ) (G : Field N → ℝ)
    (R : Field M → Field N → Prop) (d x y ε : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : @Measure Ω meas
  base : Ω → ℝ
  folded : Ω → ℝ
  first : Integrable base μ
  second : Integrable folded μ
  val : x = ∫ w, base w ∂μ
  pos : 0 < x
  lift_pos : 0 < ∫ w, folded w ∂μ
  J : ℝ
  τ : ℝ
  localCost : ℝ
  cost : |J| + localCost ≤ ε
  raw : ∀ᵐ w ∂μ, 0 < base w ∧ 0 < folded w ∧
    ∃ U V, R U V ∧
      log (base w) - log (folded w) = log (F U) - log (G V)/d + J
  independent : PatchComparison (log (∫ w, folded w ∂μ) - τ) (log y/d - τ) localCost

/-- A single comparison with no volume factor on the
incoming *total* discrepancy. -/
theorem PositiveStep.step {F : Field M → ℝ} {G : Field N → ℝ}
    {rel : Field M → Field N → Prop} {x y ε : ℝ}
    (a : PositiveStep F G rel d x y ε)
    (h : ∀ U V, rel U V → |log (F U) - log (G V)/d| ≤ A) :
    |log x - log y/d| ≤ A + ε := by
  letI := a.meas
  have first : |log x - log (∫ w, a.folded w ∂a.μ)| ≤ A + |a.J| := by
    have hx : 0 < ∫ w, a.base w ∂a.μ := a.pos.trans_eq a.val
    have hx₀ : log x = log (∫ w, a.base w ∂a.μ) := congrArg log a.val
    refine le_trans (le_of_eq (congrArg (fun z => |z - log (∫ w, a.folded w ∂a.μ)|) hx₀)) ?_
    apply log_integral_diff a.first a.second hx a.lift_pos
    filter_upwards [a.raw] with w hw
    obtain ⟨p,q,U,V,g,e⟩ := hw
    refine ⟨p,q,?_⟩
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add_left (h U V g) _)
  have last := a.independent.bound
  rw [sub_sub_sub_cancel_right] at last
  have y₀ := abs_sub_le (log x) (log (∫ w, a.folded w ∂a.μ)) (log y /d)
  exact y₀.trans ((add_le_add first last).trans (by linarith only [a.cost]))

end
end YMCS.Torus.Vacuum.Forest
