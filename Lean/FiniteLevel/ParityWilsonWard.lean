import DepthFactors
import WardInfinitesimal
import HalfTurn
/-!
# A Ward identity for the full Wilson phase Hessian

Use the real projective link chart around the trivial connection.
The imaginary part of the determinant divided by its value at the
origin gives the same quadratic term as its phase once stationarity
has been checked. The determinant is the signed regulator at level one.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}

def ratio (u : Vars N) : ℂ :=
  determinant 1 (Vacuum.lift (assemble N u)) / determinant 1 (1 : Field N)
def odd (u : Vars N) : ℝ := (ratio u).im

theorem ratio_smooth : ContDiffAt ℝ ω (ratio (N:=N)) 0 :=
  (det_field 1 (Germ.at_lift (assemble N).contDiff.contDiffAt)).div_const _

theorem odd_smooth : ContDiffAt ℝ ω (odd (N:=N)) 0 :=
  Complex.imCLM.contDiff.contDiffAt.comp 0 ratio_smooth

lemma lift_line (u : Vars N) (r : ℝ) :
    Vacuum.lift (assemble N (r • u)) = Link.field u r := by
  funext e
  let v := fun i => u (e,i)
  change curve (r • v) 1 = curve v r
  have a : Vacuum.line (r • v) 1 = Vacuum.line v r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Vacuum.line,algebra] <;> ring
  apply Subtype.ext
  simp only [curve,a]

theorem ratio_zero : ratio (0 : Vars N) = 1 := by
  have a : Vacuum.lift (assemble N 0) = 1 := by
    rw [map_zero]
    exact funext fun _ => Link.unit_curve 1
  rw [ratio,a,div_self (det_nz N 1)]

theorem ratio_stationary : D₁ (ratio (N:=N)) 0 = 0 := by
  have z (j : AngleSlot N) : D₁ ratio 0 (unit j) = 0 := by
    have eq : (unit j : Vars N) = Scalar.basis j := by
      funext i
      simp [unit,Scalar.basis,Pi.single_apply,eq_comm]
    have e : (fun r : ℝ => ratio (r • unit j)) = fun r : ℝ => ratio (r • -unit j) := by
      funext r
      rw [ratio,ratio,lift_line,lift_line,eq,← Link.rotate_field,determinant_rotated]
    have d (u : Vars N) : HasDerivAt (fun r : ℝ => ratio (r • u)) (D₁ ratio 0 u) 0 := by
      have a := der (ratio_smooth (N:=N))
      rw [← zero_smul ℝ u] at a
      have g := a.comp_hasDerivAt 0 (ray_linear u)
      rw [zero_smul] at g
      exact g
    have h := d (unit j)
    rw [e] at h
    have w := h.unique (d (-unit j))
    rw [map_neg] at w
    linear_combination w / 2
  apply ContinuousLinearMap.ext
  intro u
  rw [← split_inputs u,map_sum]
  simp [z]

theorem odd_stationary : D₁ (odd (N:=N)) 0 = 0 := by
  have h := Complex.imCLM.hasFDerivAt.comp 0 (der (ratio_smooth (N:=N)))
  exact h.fderiv.trans (by rw [ratio_stationary]; rfl)

theorem odd_ward (q : Site N → Axis → ℝ) :
    (fun x => D₁ odd x (generator q x)) =ᶠ[𝓝 0] fun _ => 0 := by
  have p : ∀ᶠ z in 𝓝 (0:Vars N × ℝ), odd (spin q z) = odd z.1 := by
    filter_upwards [rotate_near q] with z h
    rw [odd,odd,ratio,ratio,h,determinant_rotated]
  change ∀ᶠ z in 𝓝 ((0:Vars N),(0:ℝ)), _ at p
  rw [nhds_prod_eq] at p
  filter_upwards [p.curry,spin_deriv q,(odd_smooth (N:=N)).eventually (by simp)] with x e d s
  have a := der s
  rw [← spin_zero q x] at a
  have g := a.comp_hasDerivAt 0 d
  rw [spin_zero] at g
  exact g.unique ((hasDerivAt_const 0 (odd x)).congr_of_eventuallyEq e)

theorem transverse (u : Vars N) (q : Site N → Axis → ℝ) :
    D₂ odd 0 u (gradient q) = 0 := by
  have t := first_apply (reg odd_smooth) (smooth_field q) u
  rw [(same₁ (odd_ward q)).self_of_nhds,base,odd_stationary] at t
  simpa [D₁,D₂] using t.symm

#print axioms ratio_smooth
#print axioms ratio_zero
#print axioms ratio_stationary
#print axioms odd_ward
#print axioms transverse
end YMCS.Curvature.Block.Wilson
end
