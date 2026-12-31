import ParityDetHessian
/-!
# Wilson phase Hessian as a pair of finite Dirac traces

Normalize the operator on the left by the actual free inverse.
The determinant ratio is then the determinant near the identity.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate Matrix.Norms.Elementwise
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}

abbrev Operator (N : Shape) := Matrix (State N) (State N) ℂ

def free (N : Shape) := Torus.dirac (1 : Field N)
def operatorAt (u : Vars N) := Torus.dirac (Vacuum.lift (assemble N u))
def dressed (u : Vars N) := (free N)⁻¹ * operatorAt u

lemma free_unit (N : Shape) : IsUnit (free N).det := by
  apply isUnit_iff_ne_zero.mpr
  simpa [determinant,free] using det_nz N 1

lemma operator_zero : operatorAt (0:Vars N) = free N := by
  have a : Vacuum.lift (assemble N 0) = 1 := by
    rw [map_zero]
    exact funext fun _ => Link.unit_curve 1
  rw [operatorAt,a]
  rfl

lemma dressed_zero : dressed (0:Vars N) = 1 := by
  rw [dressed,operator_zero,Matrix.nonsing_inv_mul _ (free_unit N)]

lemma dressed_ratio : Matrix.det ∘ (dressed (N:=N)) = ratio := by
  funext u
  change ((free N)⁻¹ * operatorAt u).det = _
  have e : ratio u = (operatorAt u).det / (free N).det := by
    simp [ratio,operatorAt,free,determinant]
  rw [e,eq_div_iff (free_unit N).ne_zero,Matrix.det_mul,mul_right_comm,
    Matrix.det_nonsing_inv_mul_det _ (free_unit N),one_mul]

lemma matrix_reg {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {T : E → Matrix ι ι ℂ}
    (h : ∀ i j, ContDiffAt ℝ ω (fun w => T w i j) x) : ContDiffAt ℝ ω T x := by
  let ofMat : (ι → ι → ℂ) →L[ℝ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have v : ContDiffAt ℝ ω (fun w i j => T w i j) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i)
  exact ofMat.contDiff.contDiffAt.comp x v

theorem operator_smooth : ContDiffAt ℝ ω (operatorAt (N:=N)) 0 := by
  let U := fun u => Vacuum.lift (assemble N u)
  have a : Vacuum.Germ.FieldAt U 0 := Vacuum.Germ.at_lift (assemble N).contDiff.contDiffAt
  have e (i : Axis) (x y : Site N) (c d : Color) :
      ContDiffAt ℝ ω (fun w => Torus.shift (U w) i x y c d) 0 := by
    unfold Torus.shift
    split
    · exact contDiffAt_const.mul (a _ _ _)
    exact contDiffAt_const
  apply matrix_reg
  intro i j
  simp only [operatorAt,Torus.dirac,Matrix.of_apply,Torus.hop]
  exact contDiffAt_const.sub (ContDiffAt.sum fun μ _ =>
    (contDiffAt_const.mul (e μ _ _ _ _)).add
      (contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp 0 (e μ _ _ _ _))))

def propagate (N : Shape) : Operator N →L[ℝ] Operator N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => (free N)⁻¹ * X
    map_add' := fun _ _ => mul_add ..
    map_smul' := fun _ _ => Matrix.mul_smul .. }

lemma dressed_smooth : ContDiffAt ℝ ω (dressed (N:=N)) 0 :=
  (propagate N).contDiff.contDiffAt.comp _ operator_smooth

theorem trace_zero (u : Vars N) : (D₁ dressed 0 u).trace = 0 := by
  have e := comp₁ dressed_smooth (smooth_det _) u
  rw [dressed_ratio,ratio_stationary,dressed_zero,det_linear] at e
  exact e.symm

theorem trace_pair (u v : Vars N) :
    D₂ odd 0 u v = ((D₂ dressed 0 u v).trace -
      (D₁ dressed 0 u * D₁ dressed 0 v).trace).im := by
  have e := comp₂ dressed_smooth (smooth_det _) u v
  rw [dressed_ratio,dressed_zero,det_linear,det_hessian,trace_zero,zero_mul,
    zero_sub,← sub_eq_add_neg] at e
  change D₂ (Complex.imCLM ∘ ratio) 0 u v = _
  rw [linear₂ _ ratio_smooth,e]
  rfl

#print axioms dressed_ratio
#print axioms operator_smooth
#print axioms trace_zero
#print axioms trace_pair
end YMCS.Curvature.Block.Wilson
end
