import BathUpdate
/-!
# The generator is the sum of deviations from block conditional means
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Jump
namespace Exchange
variable {I : Type}
namespace Blocks
variable (B : Blocks I X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ}
variable [TopologicalSpace I] [DiscreteTopology I]
variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ) {g : X → ℂ}
theorem one_block (cg : Continuous g) (x : X) (i : I) :
    (∫ y, (B.bath cw p z).flux g (x,y,i) ∂ν) =
      (w x : ℂ) * (g x - B.conditionalMean ν w g i x) := by
  let f := fun y => (B.move i (x,y)).1
  let r := (B.normAt ν w i x : ℂ)
  have q : r ≠ 0 := Complex.ofReal_ne_zero.mpr (B.norm_pos cw p z i x).ne'
  have t : Continuous f := ((B.cont i).comp (continuous_const.prodMk continuous_id)).fst
  have d := Complex.continuous_ofReal.comp (cw.comp t)
  have c : Integrable (fun y => (w (f y) : ℂ) * g x) ν :=
    (d.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have a : Integrable (fun y => (w (f y) : ℂ) * g (f y)) ν :=
    (d.mul (cg.comp t)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have e (y : X) : (B.bath cw p z).flux g (x,y,i) =
      (w x : ℂ) / r * ((w (f y) : ℂ) * g x - (w (f y) : ℂ) * g (f y)) := by
    change (↑(w x * w (f y) / B.normAt ν w i x) : ℂ) * (g x - g (f y)) = _
    rw [Complex.ofReal_div,Complex.ofReal_mul]
    unfold r
    ring
  simp_rw [e]
  rw [integral_const_mul,integral_sub c a,integral_mul_const,integral_complex_ofReal]
  change (w x : ℂ) / r * (r * g x - ∫ y, (w (f y) : ℂ) * g (f y) ∂ν) =
      (w x : ℂ) * (g x - (∫ y, (w (f y) : ℂ) * g (f y) ∂ν) / r)
  field_simp

variable [Fintype I] [MeasurableSpace I] [BorelSpace I]

theorem generator (cg : Continuous g) (x : X) :
    (B.bath cw p z).image (ν.prod Measure.count) w g x =
      ∑ i, (g x - B.conditionalMean ν w g i x) := by
  have c : Continuous (fun y => (B.bath cw p z).flux g (x,y)) :=
    ((B.bath cw p z).flux_cont cg).comp (continuous_const.prodMk continuous_id)
  rw [Update.image,Update.drift,integral_prod_symm _
    (c.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_count]
  simp_rw [B.one_block cw p z cg]
  rw [← Finset.mul_sum,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (p x).ne')]

end Blocks
end Exchange
end Jump

#print axioms Jump.Exchange.Blocks.one_block
#print axioms Jump.Exchange.Blocks.generator

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
