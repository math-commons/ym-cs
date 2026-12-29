import LevelQuantityControl
/-!
# Vanishing derivative of a high series with no linear words
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Slope
open Group Quantity
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape}
  {V : Words (Free l M) α} {c : α → ℂ}
theorem flat (h : Summable (fun a => ‖c a‖)) (n : ∀ a, T.d a = 1 → c a = 0) :
    HasFDerivAt (Group.read T c) (0 : Vec ι →L[ℂ] ℂ) 0 := by
  have z : Group.expansion T c 1 = 0 := by
    rw [Group.expansion]
    have zero (a : Group.fiber T 1) : multi T c a.val a.property = 0 := by
      apply norm_le_zero_iff.mp
      exact (multi_le _ _ _ _).trans (by rw [n _ a.property,norm_zero])
    simp only [zero,tsum_zero]
  have v := (Group.power T c h).hasFPowerSeriesAt.hasFDerivAt
  rw [z,map_zero] at v
  exact v

theorem stationary (hr : 0 < r) (h : Summable (fun a => ‖c a‖))
    (n : ∀ a, T.d a = 1 → c a = 0) :
    grad (Group.collect T c hr h) 0 = 0 := by
  have v (d : Addr ι) : fderiv ℂ ((Group.collect T c hr h).f d) 0 = 0 := by
    let S : Vec ι →L[ℂ] Vec ι := (5*r)⁻¹ • ContinuousLinearMap.id ℂ (Vec ι)
    have y := flat (slice T d) (c:=Group.coeff T c d) (h.subtype (· ∈ At T d))
      (fun a m => n a.val m)
    rw [← S.map_zero] at y
    exact (y.comp 0 S.hasFDerivAt).fderiv.trans (by ext; rfl)
  funext i j
  simp [grad,Source.dual,Source.collect,v]

#print axioms stationary

end Slope

end YMCS.Level.PureGuard
