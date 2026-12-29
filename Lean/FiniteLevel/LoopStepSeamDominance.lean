import LoopStepSeamScale
/-!
# The strict loss in a contact of two different spatial polygons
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

namespace Sewing
variable {α : Type*} {f : Filter α} {r : α → ℝ}

lemma thin {B : α → ℂ} {a b : ℝ} {x : ℂ}
    (p : ∀ᶠ i in f, 0 < r i) (t : Tendsto r f (𝓝 0))
    (u : Tendsto (fun i => ((r i ^ a:ℝ):ℂ)*B i) f (𝓝 x)) (l : a < b) :
    Tendsto (fun i => ((r i ^ b:ℝ):ℂ)*B i) f (𝓝 0) := by
  have b0 : 0 < b-a := by linarith
  have v := t.rpow_const (Or.inr b0.le)
  rw [Real.zero_rpow b0.ne'] at v
  have h := ((Complex.continuous_ofReal.tendsto _).comp v).mul u
  rw [Complex.ofReal_zero,zero_mul] at h
  refine h.congr' ?_
  filter_upwards [p] with i h
  dsimp
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.rpow_add h,sub_add_cancel]

theorem negligible {B : α → ℂ} {P Q L z : ℝ} {x : ℂ}
    (p : ∀ᶠ i in f, 0 < r i) (t : Tendsto r f (𝓝 0))
    (u : Tendsto (fun i => ((r i ^ charge z (2*L):ℝ):ℂ)*B i) f (𝓝 x))
    (b : 0 < z) (h : 2*L < P+Q) :
    Tendsto (fun i => ((r i ^ (charge z P+charge z Q):ℝ):ℂ)*B i) f (𝓝 0) := by
  refine thin p t u ?_
  unfold charge
  rw [← add_div,← mul_add]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (by positivity)) (by positivity)

end Sewing

end Step

#print axioms Step.Sewing.thin
#print axioms Step.Sewing.negligible

end YMCS.Torus.WilsonLoop.Time
