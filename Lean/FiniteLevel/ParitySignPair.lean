import ParityCrossScale
import ParityWickConnected
/-!
# A rank-one Gaussian covariance is the mixed quadratic coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {f : E → ℝ} (p : Poly f) (q : QuadraticPart f)

include p q in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem QuadraticPart.derivative (x y : E) :
    fderiv ℝ f x y = crossTerm f x y := by
  have k : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)
  have a := (p.diff (x+(0:ℝ) • y)).hasFDerivAt.comp_hasDerivAt 0 k
  have e : f ∘ (fun t : ℝ => x + t • y) =
      fun t : ℝ => f x + t * crossTerm f x y + t^2 * (f y - f 0) := by
    funext t
    have c : crossTerm f x (t • y) = t * crossTerm f x y :=
      map_smul (crossLinear p q x) t y
    simp only [crossTerm] at c
    simp only [Function.comp_apply,crossTerm]
    linear_combination c + q.scale p y t
  rw [e,zero_smul,add_zero] at a
  have b := (((hasDerivAt_id' (0:ℝ)).mul_const (crossTerm f x y)).const_add (f x)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (f y - f 0))
  simpa using a.unique b

include p q in
theorem cross_cov (x y : E) :
    cov (stdGaussian E) (fun z => ⟪x,z⟫ * ⟪y,z⟫) f = crossTerm f x y := by
  let A := rankOne ℝ x y
  have v : (fun z => ⟪x,z⟫ * ⟪y,z⟫) = Wick.Q A := by
    funext z
    rw [Wick.Q,rankOne_apply,real_inner_smul_right,real_inner_comm z,mul_comm]
  have a : Wick.shift A f = fun z => crossLinear p q x z * ⟪y,z⟫ := by
    funext z
    rw [Wick.shift,rankOne_apply,map_smul,smul_eq_mul,q.derivative p,
      cross_symm,cross_linear,mul_comm]
  rw [v,Wick.cov_shift A p,a,stein (Poly.lin (crossLinear p q x)) y]
  simp only [ContinuousLinearMap.fderiv,integral_const,probReal_univ,one_smul,cross_linear]

#print axioms QuadraticPart.derivative
#print axioms cross_cov
end YMCS.Curvature.Block.Matching
end
