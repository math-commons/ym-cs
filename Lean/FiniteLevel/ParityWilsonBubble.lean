import ParitySingleTrace
/-!
# The full finite Wilson bubble

The single-propagator contact term is odd under simultaneous reversal
of the projective inputs. Its entire second differential vanishes.
Only the negative trace of the two dressed first variations survives.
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

def readTrace (N : Shape) : Operator N →L[ℝ] ℝ :=
  Complex.imCLM.comp (LinearMap.toContinuousLinearMap {
    toFun := Matrix.trace
    map_add' := fun _ _ => Matrix.trace_add ..
    map_smul' := fun _ _ => Matrix.trace_smul .. })

lemma contact_smooth : ContDiffAt ℝ ω (contact (N:=N)) 0 :=
  (readTrace N).contDiff.contDiffAt.comp _ dressed_smooth

lemma contact_stationary : D₁ (contact (N:=N)) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change D₁ (readTrace N ∘ dressed) 0 u = 0
  erw [comp₁ dressed_smooth (readTrace N).contDiff.contDiffAt,
    show D₁ (readTrace N) (dressed 0) = readTrace N from (readTrace N).hasFDerivAt.fderiv]
  change (D₁ dressed 0 u).trace.im = 0
  rw [trace_zero,Complex.zero_im]

theorem no_contact (u v : Vars N) : (D₂ dressed 0 u v).trace.im = 0 := by
  let T := -ContinuousLinearMap.id ℝ (Vars N)
  let S := -ContinuousLinearMap.id ℝ ℝ
  have e : contact ∘ T = S ∘ contact := funext contact_odd
  have a : ContDiffAt ℝ ω contact (T 0) := by rw [map_zero]; exact contact_smooth
  have k := comp₂ (x:=0) T.contDiff.contDiffAt a u v
  rw [e,linear₂ S contact_smooth,map_zero,contact_stationary,
    show D₁ T 0 = T from T.hasFDerivAt.fderiv,_root_.zero_apply,zero_add] at k
  change -D₂ contact 0 u v = D₂ contact 0 (-u) (-v) at k
  simp only [map_neg,_root_.neg_apply,neg_neg] at k
  have n : D₂ (readTrace N ∘ dressed) 0 u v = 0 := by
    change D₂ contact 0 u v = 0
    linarith
  erw [linear₂ (readTrace N) dressed_smooth] at n
  exact n

def vertex (N : Shape) := D₁ (operatorAt (N:=N)) 0

lemma first_dressed (u : Vars N) : D₁ dressed 0 u = (free N)⁻¹ * vertex N u := by
  change D₁ (propagate N ∘ operatorAt) 0 u = _
  erw [comp₁ operator_smooth (propagate N).contDiff.contDiffAt,
    show D₁ (propagate N) (operatorAt 0) = propagate N from (propagate N).hasFDerivAt.fderiv]
  rfl

theorem bubble (u v : Vars N) :
    D₂ odd 0 u v =
      -(((free N)⁻¹ * vertex N u * ((free N)⁻¹ * vertex N v)).trace.im) := by
  rw [trace_pair,Complex.sub_im,no_contact,zero_sub,first_dressed,first_dressed]

#print axioms no_contact
#print axioms first_dressed
#print axioms bubble
end YMCS.Curvature.Block.Wilson
end
