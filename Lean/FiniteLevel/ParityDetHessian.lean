import ParityWilsonPhase
import DetVariation
/-!
# Second variation of the determinant at the identity

Differentiate det(X (1+tB)) in t and then in X. This avoids
differentiating the inverse and makes the contact term explicit.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset Matrix
open scoped Classical ContDiff Matrix.Norms.Elementwise
namespace YMCS.Curvature.Block.Wilson
open YMCS.Variation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def entry (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => X i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def post (B : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => X * B
    map_add' := fun _ _ => add_mul ..
    map_smul' := fun _ _ => Matrix.smul_mul .. }

lemma smooth_det (X : Matrix ι ι ℂ) : ContDiffAt ℝ ω Matrix.det X :=
  determinant_reg (T:=fun X => X) fun i j => (entry i j).contDiff.contDiffAt

lemma det_action (X B : Matrix ι ι ℂ) :
    D₁ Matrix.det X (X * B) = X.det * B.trace := by
  have d := der (smooth_det X)
  have z : HasDerivAt (fun t : ℝ => X + t • (X * B)) (X * B) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (X * B)).const_add X)
  have a : HasFDerivAt Matrix.det (D₁ Matrix.det X) (X + (0:ℝ) • (X * B)) := by
    rw [zero_smul,add_zero]; exact d
  have g := TraceSeries.at_identity B
  rw [← Complex.ofReal_zero] at g
  have p := (a.comp_hasDerivAt 0 z)
  refine p.unique ((g.comp_ofReal.const_mul X.det).congr_of_eventuallyEq ?_)
  filter_upwards with t
  change (X + t • (X*B)).det = X.det * (1 + (t:ℂ) • B).det
  rw [← det_mul,mul_add,mul_one,Matrix.mul_smul]
  rfl

lemma det_linear (A : Matrix ι ι ℂ) :
    D₁ Matrix.det 1 A = A.trace := by simpa using det_action 1 A

theorem det_hessian (A B : Matrix ι ι ℂ) :
    D₂ Matrix.det 1 A B = A.trace * B.trace - (A * B).trace := by
  let m : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap {
    toFun := fun z => z * B.trace
    map_add' := fun _ _ => add_mul ..
    map_smul' := fun _ _ => smul_mul_assoc .. }
  have f : (fun X => D₁ Matrix.det X (post B X)) = m ∘ Matrix.det :=
    funext fun X => det_action X B
  have p := first_apply (reg (smooth_det 1)) (post B).contDiff.contDiffAt A
  erw [f,comp₁ (smooth_det 1) m.contDiff.contDiffAt,show D₁ m (1:Matrix ι ι ℂ).det = m from m.hasFDerivAt.fderiv,
    show D₁ (post B) 1 = post B from (post B).hasFDerivAt.fderiv,det_linear,det_linear] at p
  change A.trace * B.trace = (A*B).trace + D₂ Matrix.det 1 A (1 * B) at p
  rw [one_mul] at p
  exact eq_sub_of_add_eq' p.symm

#print axioms det_action
#print axioms det_hessian
end YMCS.Curvature.Block.Wilson
end
