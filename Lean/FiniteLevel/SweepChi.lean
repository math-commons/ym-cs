import SweepCross
/-!
# A chi-squared bound on the correlation of the two surviving blocks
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
def differenceWeight (ν : Measure X) (w : X → ℝ) (x : X) :=
  w x - marginal B ν w x / (∫ x, w x ∂ν)

def chi (ν : Measure X) (w : X → ℝ) :=
  ∫ x, differenceWeight B ν w x ^ 2 / marginal B ν w x ∂ν

lemma square_bound (u v : ℂ) (a b t : ℝ) (h : 0 < b) :
    0 ≤ t*t*(a^2 / b) + 2*t*(a * realPair u v) + b * (‖u‖^2 * ‖v‖^2) := by
  have c : (realPair u v)^2 ≤ ‖u‖^2 * ‖v‖^2 := by
    have k := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (u * conj v)) 2
    simpa only [realPair,sq_abs,norm_mul,mul_pow,RCLike.norm_conj] using k
  apply nonneg_of_mul_nonneg_left _ h
  field_simp
  nlinarith only [sq_nonneg (t*a+b*realPair u v),mul_le_mul_of_nonneg_left c (sq_nonneg b)]

omit [T2Space X] [SecondCountableTopology X] in
lemma marginal_pos (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ) (x : X) :
    0 < marginal B ν w x :=
  positive (((density_cont cw).comp (B.cont ())).comp (continuous_const.prodMk continuous_id))
    (fun _ => mul_pos (p _) (p _)) z

variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

theorem covariance (a : Valid B ν) (cf : Continuous f) (cg : Continuous g)
    (d : Reads B f) (e : Stays B g) (hf : (∫ x, (w x : ℂ) * f x ∂ν) = 0) :
    (bilinear ν w g f)^2 ≤ chi B ν w *
      ((∫ x, w x * ‖g x‖^2 ∂ν) * ∫ x, w x * ‖f x‖^2 ∂ν) := by
  have m : Continuous (marginal B ν w) := marginal_cont B cw
  have c : Continuous (differenceWeight B ν w) := cw.sub (m.div_const _)
  have j := pair_cont cg cf
  have q : (∫ x, differenceWeight B ν w x * realPair (g x) (f x) ∂ν) = bilinear ν w g f := by
    let W := ∫ x, w x ∂ν
    have i : Integrable (fun x => w x * realPair (g x) (f x)) ν := continuous_int (cw.mul j)
    have t : Integrable (fun x => marginal B ν w x * realPair (g x) (f x) / W) ν :=
      continuous_int ((m.mul j).div_const _)
    simp only [differenceWeight,sub_mul,div_mul_eq_mul_div]
    rw [integral_sub i t,integral_div,free_pair B a cw cf cg d e hf,zero_div,sub_zero]
    rfl
  rw [← q,← free_norm B a cw cf cg d e]
  apply quadratic
  apply quadratic_average ((c.pow 2).div m (fun x => (marginal_pos B cw p z x).ne'))
    (c.mul j) (m.mul ((cg.norm.pow 2).mul (cf.norm.pow 2)))
  exact fun x t => square_bound _ _ _ _ _ (marginal_pos B cw p z x)

end Sweep

#print axioms Sweep.square_bound
#print axioms Sweep.marginal_pos
#print axioms Sweep.covariance

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
