import StableHessian
/-! Partial derivatives of a finite-dimensional stationary value, with the
mixed column represented by a vector in the high space. -/
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
noncomputable section
namespace YMCS.Stationary
namespace Reduced
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {J : E × F → ℝ} {z : E × F}

def gradient (J : E × F → ℝ) (z : E × F) :=
  (InnerProductSpace.toDual ℝ F).symm (score J z)

def high (J : E × F → ℝ) (z : E × F) : F →L[ℝ] F :=
  fderiv ℝ (gradient J) z ∘L ContinuousLinearMap.inr ℝ E F

def cross (J : E × F → ℝ) (z : E × F) (e : E) :=
  fderiv ℝ (gradient J) z (e,0)

def low (J : E × F → ℝ) (z : E × F) (e c : E) :=
  fderiv ℝ (fderiv ℝ J) z (c,0) (e,0)

def probe (J : E × F → ℝ) (e : E) (z : E × F) := fderiv ℝ J z (e,0)

lemma smooth (a : ContDiffAt ℝ ω J z) : ContDiffAt ℝ ω (gradient J) z :=
  (InnerProductSpace.toDual ℝ F).symm.contDiff.contDiffAt.comp _ (regular_score a)

lemma high_eq (a : ContDiffAt ℝ ω J z) (x : F) :
    high J z x = hessian J z x := by
  have h := ((InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp z
    ((regular_score a).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv (0,x)

omit [FiniteDimensional ℝ F] in
lemma eval_score (a : DifferentiableAt ℝ J z) (x : F) :
    score J z x = fderiv ℝ J z (0,x) := by
  have v := a.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  exact DFunLike.congr_fun v.fderiv x

lemma inner_eq (a : ContDiffAt ℝ ω J z) (v : E × F) (x : F) :
    inner ℝ (fderiv ℝ (gradient J) z v) x = fderiv ℝ (fderiv ℝ J) z v (0,x) := by
  let L := (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have d := L.hasFDerivAt.comp z ((regular_score a).differentiableAt (by simp)).hasFDerivAt
  have eq : (fun z => score J z x) =ᶠ[𝓝 z] fun z => fderiv ℝ J z (0,x) := by
    filter_upwards [a.eventually (by simp)] with p hp
    exact eval_score (hp.differentiableAt (by simp)) _
  have left := (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp z
    ((regular_score a).differentiableAt (by simp)).hasFDerivAt
  have right := (ContinuousLinearMap.apply ℝ ℝ (0,x) (E := E × F)).hasFDerivAt.comp z
    a.analyticAt.fderiv.differentiableAt.hasFDerivAt
  have h := DFunLike.congr_fun ((left.congr_of_eventuallyEq eq.symm).unique right) v
  rw [show fderiv ℝ (gradient J) z = _ from d.fderiv]
  exact InnerProductSpace.toDual_symm_apply.trans h

lemma slope (a : ContDiffAt ℝ ω J z) (e c : E) (x : F) :
    fderiv ℝ (probe J e) z (c,x) = low J z e c + inner ℝ (cross J z e) x := by
  let b : E × F := (e,0)
  have d := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z
    a.analyticAt.fderiv.differentiableAt.hasFDerivAt
  rw [show fderiv ℝ (probe J e) z = _ from d.fderiv]
  change fderiv ℝ (fderiv ℝ J) z (c,x) (e,0) = _
  rw [show (c,x) = (c,(0:F)) + ((0:E),x) by simp [Prod.mk_add_mk],map_add,
    _root_.add_apply,low,cross,inner_eq a,a.isSymmSndFDerivAt_of_omega (0,x) (e,0)]

end Reduced
end YMCS.Stationary
