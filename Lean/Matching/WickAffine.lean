import ParityWickTrace
import ParityGaussianCarry
/-!
# Cumulants of affine quadratic forms of a standard Gaussian
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace YMCS.CloverTail.Moments
open YMCS.Curvature.Block.Matching
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier (gaussian_inner)

section Algebra
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ : Average E) {h k f g : E → ℝ}

theorem rotate (h f g : E → ℝ) : μ.third h f g = μ.third f g h := by
  simp only [Average.third,Average.cov,mul_comm,mul_left_comm]
  ring

lemma third_add (u : Poly h) (v : Poly k) (a : Poly f) (b : Poly g) :
    μ.third (fun z => h z + k z) f g = μ.third h f g + μ.third k f g := by
  rw [Average.third,μ.cov_flip,μ.cov_add (a.mul b) u v,
    μ.cov_flip _ g,μ.cov_add b u v,μ.cov_flip _ f,μ.cov_add a u v,
    μ.cov_flip _ h,μ.cov_flip _ k,μ.cov_flip g h,μ.cov_flip g k,
    μ.cov_flip f h,μ.cov_flip f k,Average.third,Average.third]
  ring

lemma third_middle (u : Poly h) (v : Poly k) (a : Poly f) (b : Poly g) :
    μ.third f (fun z => h z + k z) g = μ.third f h g + μ.third f k g := by
  rw [rotate,third_add μ u v b a,← rotate μ f h g,← rotate μ f k g]

lemma third_right (u : Poly h) (v : Poly k) (a : Poly f) (b : Poly g) :
    μ.third f g (fun z => h z + k z) = μ.third f g h + μ.third f g k := by
  rw [μ.swap,third_middle μ u v a b,μ.swap f h,μ.swap f k]

lemma third_const (c : ℝ) (u : Poly h) (a : Poly f) (b : Poly g) :
    μ.third (fun z => c + h z) f g = μ.third h f g := by
  rw [third_add μ (.const c) u a b,μ.constant,zero_add]

lemma cov_const (c : ℝ) (u : Poly h) (a : Poly f) :
    μ.cov (fun z => c + h z) f = μ.cov h f := by
  rw [μ.cov_flip,μ.cov_add a (.const c) u,μ.cov_flip f h,μ.cov_flip]
  simp only [Average.cov,μ.scale,μ.const,sub_self,zero_add]
end Algebra

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Wick (Q tr Q_poly)
def lin (a z : E) := ⟪a,z⟫
def fluct (A : E →L[ℝ] E) (x z : E) := Q A z + lin x z
variable (A B D : E →L[ℝ] E) (x y z : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma lin_poly : Poly (lin x) := Poly.lin (innerSL ℝ x)

omit [MeasurableSpace E] [BorelSpace E] in
lemma fluct_poly : Poly (fluct A x) := (Q_poly A).add (lin_poly x)

lemma odd {f : E → ℝ} (p : Poly f) (a : ∀ z, f (-z) = - f z) :
    (Average.gaussian (stdGaussian E)).eval f = 0 := by
  let R : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have e := integral_map (μ:=stdGaussian E) R.continuous.aemeasurable
    p.continuous.aestronglyMeasurable
  rw [stdGaussian_map] at e
  simp only [show ∀ z, R z = -z from fun _ => rfl,a,integral_neg] at e
  change (∫ z, f z ∂stdGaussian E) = 0
  linarith only [e]

lemma lin_zero : (Average.gaussian (stdGaussian E)).eval (lin x) = 0 :=
  odd (lin_poly x) fun _ => inner_neg_right _ _

lemma qlin_zero : (Average.gaussian (stdGaussian E)).eval (fun z => Q A z * lin x z) = 0 :=
  odd ((Q_poly A).mul (lin_poly x)) fun z => by simp [Q,lin]

lemma cov_lin : (Average.gaussian (stdGaussian E)).cov (lin x) (lin y) = ⟪x,y⟫ := by
  rw [Average.cov,lin_zero,zero_mul,sub_zero]
  exact gaussian_inner x y

lemma cov_mixed : (Average.gaussian (stdGaussian E)).cov (Q A) (lin x) = 0 := by
  rw [Average.cov,qlin_zero,lin_zero,mul_zero,sub_self]

lemma cov_fluct (a : A.toLinearMap.IsSymmetric) :
    (Average.gaussian (stdGaussian E)).cov (fluct A x) (fluct B y) = 2 * tr (A.comp B) + ⟪x,y⟫ := by
  rw [Average.cov_flip,show fluct A x = (fun z => Q A z + lin x z) from rfl,(Average.gaussian (stdGaussian E)).cov_add (fluct_poly B y) (Q_poly A) (lin_poly x),
    (Average.gaussian (stdGaussian E)).cov_flip _ (Q A),(Average.gaussian (stdGaussian E)).cov_flip _ (lin x)]
  unfold fluct
  rw [(Average.gaussian (stdGaussian E)).cov_add (Q_poly A) (Q_poly B) (lin_poly y),
    (Average.gaussian (stdGaussian E)).cov_add (lin_poly x) (Q_poly B) (lin_poly y),cov_mixed,(Average.gaussian (stdGaussian E)).cov_flip (lin x) (Q B),
    cov_mixed,cov_lin,add_zero,zero_add]
  exact congrArg (· + ⟪x,y⟫) (Wick.cov_Q A B a)

#print axioms cov_fluct

lemma odd_third :
    (Average.gaussian (stdGaussian E)).third (lin x) (lin y) (lin z) = 0 := by
  have e : (Average.gaussian (stdGaussian E)).eval (fun w => lin x w * (lin y w * lin z w)) = 0 :=
    odd ((lin_poly x).mul ((lin_poly y).mul (lin_poly z))) fun w => by simp [lin]
  rw [Average.third,Average.cov,e,lin_zero,lin_zero,lin_zero]
  ring

lemma one_linear :
    (Average.gaussian (stdGaussian E)).third (lin x) (Q A) (Q B) = 0 := by
  have e : (Average.gaussian (stdGaussian E)).eval (fun w => lin x w * (Q A w * Q B w)) = 0 :=
    odd ((lin_poly x).mul ((Q_poly A).mul (Q_poly B))) fun w => by simp [lin,Q]
  rw [Average.third,(Average.gaussian (stdGaussian E)).cov_flip _ (Q A),(Average.gaussian (stdGaussian E)).cov_flip _ (Q B),cov_mixed,cov_mixed,
    Average.cov,e,lin_zero]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma directional (a : A.toLinearMap.IsSymmetric) :
    Wick.shift A (lin x) = lin (A x) := by
  funext w
  change fderiv ℝ (innerSL ℝ x) w (A w) = ⟪A x,w⟫
  rw [ContinuousLinearMap.fderiv]
  exact (a x w).symm

lemma two_linear (a : A.toLinearMap.IsSymmetric) :
    (Average.gaussian (stdGaussian E)).third (Q A) (lin x) (lin y) = 2 * ⟪x,A y⟫ := by
  change YMCS.Curvature.Jet.Response.third (stdGaussian E) (Q A) (lin x) (lin y) = _
  rw [Wick.third_shift _ (lin_poly x) (lin_poly y),directional A y a,directional A x a]
  change (Average.gaussian (stdGaussian E)).cov (lin x) (lin (A y)) + (Average.gaussian (stdGaussian E)).cov (lin y) (lin (A x)) = _
  rw [cov_lin,cov_lin,real_inner_comm (A x),show ⟪A x,y⟫ = ⟪x,A y⟫ from a x y,two_mul]

theorem third_fluct (a : A.toLinearMap.IsSymmetric) (b : B.toLinearMap.IsSymmetric)
    (d : D.toLinearMap.IsSymmetric) :
    (Average.gaussian (stdGaussian E)).third (fluct A x) (fluct B y) (fluct D z) =
      8 * tr (A.comp (B.comp D)) + 2 * ⟪y,A z⟫ + 2 * ⟪z,B x⟫ + 2 * ⟪x,D y⟫ := by
  have base : (Average.gaussian (stdGaussian E)).third (Q A) (Q B) (Q D) = 8 * tr (A.comp (B.comp D)) :=
    Wick.third_trace A B D a b d
  unfold fluct
  rw [third_add _ (Q_poly A) (lin_poly x) ((Q_poly B).add (lin_poly y)) ((Q_poly D).add (lin_poly z)),
    third_middle _ (Q_poly B) (lin_poly y) (Q_poly A) ((Q_poly D).add (lin_poly z)),
    third_middle _ (Q_poly B) (lin_poly y) (lin_poly x) ((Q_poly D).add (lin_poly z)),
    third_right _ (Q_poly D) (lin_poly z) (Q_poly A) (Q_poly B),
    third_right _ (Q_poly D) (lin_poly z) (Q_poly A) (lin_poly y),
    third_right _ (Q_poly D) (lin_poly z) (lin_poly x) (Q_poly B),
    third_right _ (Q_poly D) (lin_poly z) (lin_poly x) (lin_poly y),
    base,← rotate _ (lin z) (Q A) (Q B),one_linear,
    rotate _ (Q A) (lin y) (Q D),one_linear,two_linear A y z a,
    one_linear,rotate _ (lin x) (Q B) (lin z),two_linear B z x b,
    ← rotate _ (Q D) (lin x) (lin y),two_linear D x y d,odd_third]
  ring

#print axioms third_fluct

def affine (A : E →L[ℝ] E) (x : E) (c : ℝ) (u : E) := c + fluct A x u

variable (c d e : ℝ)
omit [MeasurableSpace E] [BorelSpace E] in
lemma affine_poly : Poly (affine A x c) := (Poly.const c).add (fluct_poly A x)

theorem affine_mean : (Average.gaussian (stdGaussian E)).eval (affine A x c) = c + tr A := by
  unfold affine fluct
  rw [(Average.gaussian (stdGaussian E)).add (.const c) ((Q_poly A).add (lin_poly x)),(Average.gaussian (stdGaussian E)).const,(Average.gaussian (stdGaussian E)).add (Q_poly A) (lin_poly x),
    lin_zero,add_zero]
  exact congrArg (c + ·) (Wick.mean A)

theorem affine_cov (a : A.toLinearMap.IsSymmetric) :
    (Average.gaussian (stdGaussian E)).cov (affine A x c) (affine B y d) = 2 * tr (A.comp B) + ⟪x,y⟫ := by
  unfold affine
  rw [cov_const _ c (fluct_poly A x) ((Poly.const d).add (fluct_poly B y)),
    (Average.gaussian (stdGaussian E)).cov_flip,cov_const _ d (fluct_poly B y) (fluct_poly A x),
    (Average.gaussian (stdGaussian E)).cov_flip,cov_fluct A B x y a]

theorem affine_third (a : A.toLinearMap.IsSymmetric) (b : B.toLinearMap.IsSymmetric)
    (k : D.toLinearMap.IsSymmetric) :
    (Average.gaussian (stdGaussian E)).third (affine A x c) (affine B y d) (affine D z e) =
      8 * tr (A.comp (B.comp D)) + 2 * ⟪y,A z⟫ + 2 * ⟪z,B x⟫ + 2 * ⟪x,D y⟫ := by
  unfold affine
  rw [third_const _ c (fluct_poly A x) ((Poly.const d).add (fluct_poly B y))
      ((Poly.const e).add (fluct_poly D z)),rotate,
    third_const _ d (fluct_poly B y) ((Poly.const e).add (fluct_poly D z)) (fluct_poly A x),
    rotate,third_const _ e (fluct_poly D z) (fluct_poly A x) (fluct_poly B y),
    rotate,third_fluct A B D x y z a b k]

#print axioms affine_mean
#print axioms affine_cov
#print axioms affine_third

end YMCS.CloverTail.Moments
end
