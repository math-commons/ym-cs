import LoopStepWordPath
/-!
# A measured ratio with a nonzero Haar denominator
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

namespace Step
open Reference Vacuum.Forest

namespace Word

theorem price {a b d : ℂ} {ε : ℝ} (h : ε ≤ 1/8)
    (ha : ‖a-1/4‖ ≤ ε) (hb : ‖b-1/4‖ ≤ ε) (hd : ‖d-1/16‖ ≤ ε) :
    a*b ≠ 0 ∧ ‖d/(a*b)-1‖ ≤ 104*ε := by
  have eq : ((1/4:ℝ):ℂ) = 1/4 := by norm_num
  have eq' : ((1/4:ℝ):ℂ)^2 = 1/16 := by norm_num
  rw [← eq] at ha hb
  obtain ⟨p,q⟩ := product_discount (A:=1/4) (by norm_num) (by linarith) ha hb
  have m : 0 < ‖a*b‖ := by linarith
  have n := norm_pos_iff.mp m
  refine ⟨n,?_⟩
  rw [div_sub_one n,norm_div,div_le_iff₀ m]
  rw [eq'] at q
  have z := norm_sub_le (d-1/16) (a*b-1/16)
  rw [sub_sub_sub_cancel_right] at z
  nlinarith [(norm_nonneg _).trans hd]

end Word
end Step

#print axioms Step.Word.price

end YMCS.Torus.WilsonLoop.Time
