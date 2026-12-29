import SweepLoss
/-!
# Two independently sampled functions with the same mean give the sum of their variances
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
omit [T2Space X] in
lemma cross_mean (cf : Continuous f) (cg : Continuous g) :
    (∫ t, realPair (f t.1) (g t.2) ∂ν.prod ν) =
      realPair (∫ x, f x ∂ν) (∫ y, g y ∂ν) := by
  have c : Continuous (fun t : X × X => f t.1 * conj (g t.2)) :=
    (cf.comp continuous_fst).mul (Complex.continuous_conj.comp (cg.comp continuous_snd))
  have u := c.integrable_of_hasCompactSupport (μ:=ν.prod ν) (.of_compactSpace _)
  simp only [realPair,← Complex.reCLM_apply]
  rw [Complex.reCLM.integral_comp_comm u,integral_prod _ u]
  simp_rw [integral_const_mul,integral_conj,integral_mul_const]

def two (w : X → ℝ) (f g : X → ℂ) (t : X × X) :=
  w t.1 * w t.2 * ‖f t.1 - g t.2‖^2

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [CompactSpace X]
    [BorelSpace X] in
lemma two_cont (cw : Continuous w) (cf : Continuous f) (cg : Continuous g) :
    Continuous (two w f g) :=
  ((cw.comp continuous_fst).mul (cw.comp continuous_snd)).mul
    (((cf.comp continuous_fst).sub (cg.comp continuous_snd)).norm.pow 2)

omit [T2Space X] in
theorem independent (cw : Continuous w) (cf : Continuous f) (cg : Continuous g)
    (h : (∫ x, (w x : ℂ) * f x ∂ν) = ∫ x, (w x : ℂ) * g x ∂ν) :
    (∫ t, two w f g t ∂ν.prod ν) = spread ν w f + spread ν w g := by
  let a := fun x => (w x : ℂ) * f x
  let b := fun x => (w x : ℂ) * g x
  have ca : Continuous a := (Complex.continuous_ofReal.comp cw).mul cf
  have cb : Continuous b := (Complex.continuous_ofReal.comp cw).mul cg
  have e (t : X × X) : two w f g t =
      (w t.1 * ‖f t.1‖^2) * w t.2 + w t.1 * (w t.2 * ‖g t.2‖^2)
       - 2 * realPair (a t.1) (b t.2) := by
    rw [two,difference]
    unfold a b
    rw [Update.real_move]
    simp only [realPair,mul_assoc,Complex.re_ofReal_mul]
    ring
  have u : Continuous (fun t : X × X => w t.1 * ‖f t.1‖^2 * w t.2) :=
    ((cw.mul (cf.norm.pow 2)).comp continuous_fst).mul (cw.comp continuous_snd)
  have v : Continuous (fun t : X × X => w t.1 * (w t.2 * ‖g t.2‖^2)) :=
    (cw.comp continuous_fst).mul ((cw.mul (cg.norm.pow 2)).comp continuous_snd)
  have s : Integrable (fun t : X × X => w t.1 * ‖f t.1‖^2 * w t.2 +
      w t.1 * (w t.2 * ‖g t.2‖^2)) (ν.prod ν) := continuous_int (u.add v)
  have t : Integrable (fun t : X × X => 2 * realPair (a t.1) (b t.2)) (ν.prod ν) :=
    continuous_int (continuous_const.mul (pair_cont (ca.comp continuous_fst) (cb.comp continuous_snd)))
  simp_rw [e]
  rw [integral_sub s t,integral_add (continuous_int u) (continuous_int v),integral_const_mul,
    cross_mean ca cb,integral_prod _ (continuous_int u),integral_prod _ (continuous_int v)]
  have d (x : ℂ) : realPair x x = ‖x‖^2 := by
    rw [realPair,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [a,b,spread,h,d,integral_const_mul,integral_mul_const]
  ring

end Sweep

#print axioms Sweep.cross_mean
#print axioms Sweep.two_cont
#print axioms Sweep.independent

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
