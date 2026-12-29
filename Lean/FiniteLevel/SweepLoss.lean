import SweepMean
/-!
# One averaging step removes precisely its weighted mean-square displacement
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

namespace Sweep
open Jump Jump.Exchange Variance
variable (B C : Blocks Unit X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ} {f g : X → ℂ}
def loss (ν : Measure X) (w : X → ℝ) (f : X → ℂ) :=
  (∫ x, w x ∂ν) * (∫ x, w x * ‖f x - avg B ν w f x‖^2 ∂ν)

variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

theorem mean (a : Valid B ν) (cf : Continuous f) :
    (∫ x, (w x : ℂ) * avg B ν w f x ∂ν) = ∫ x, (w x : ℂ) * f x ∂ν := by
  have c := Complex.continuous_ofReal.comp cw
  have t := centered B cw p z a cf
  simp only [mul_sub] at t
  have i : Integrable (fun x => (w x : ℂ) * f x) ν :=
    (c.mul cf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have j : Integrable (fun x => (w x : ℂ) * avg B ν w f x) ν :=
    (c.mul (smooth B cw p z cf)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub i j] at t
  exact (sub_eq_zero.mp t).symm

theorem drop (a : Valid B ν) (cf : Continuous f) :
    spread ν w f = loss B ν w f + spread ν w (avg B ν w f) := by
  let g := avg B ν w f
  have cg : Continuous g := smooth B cw p z cf
  have ct : (∫ x, (w x : ℂ) * (g x - f x) ∂ν) = 0 := by
    simp_rw [← neg_sub (f _) (g _),mul_neg,integral_neg]
    rw [show g = avg B ν w f from rfl,centered B cw p z a cf,neg_zero]
  have d : bilinear ν w g (fun x => g x - f x) = 0 := by
    have h : bilinear ν w g (fun x => f x - g x) = 0 := orthogonal B cw p z a cf
    have i (x) : g x - f x = -(f x - g x) := (neg_sub _ _).symm
    simp only [bilinear,realPair] at h ⊢
    simp only [i,map_neg,mul_neg,Complex.neg_re,integral_neg,h,neg_zero]
  have t := centered_expansion (h:=fun x => g x - f x) cw cg (cg.sub cf) ct
  rw [d,mul_zero,sub_zero,show (fun x => g x - (g x - f x)) = f by ext; simp,add_comm] at t
  have s : spread ν w (fun x => g x - f x) = loss B ν w f := by
    rw [spread,ct,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
    simp_rw [norm_sub_rev (g _) (f _)]
    rfl
  rw [s] at t
  exact t

end Sweep

#print axioms Sweep.mean
#print axioms Sweep.drop

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
