import PulseFlux
/-!
# A bounded oscillation on a single face and its exact signed action ratio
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

def wave (s : ℝ) := Complex.exp (angle s)
lemma wave_norm (s : ℝ) : ‖wave s‖ = 1 := by simp [wave,Complex.norm_exp,angle]
lemma wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp only [wave,angle,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_cont : Continuous wave := by unfold wave angle; fun_prop

variable (x : Base N) (i : Plane.Edge N)
lemma local_wave (a : Line N) (r : ℝ) :
    Factor (fun U => wave (r * flux e x i (U,a))) := by
  refine Factor.basic (slot e i) (wave_cont.comp
    (continuous_const.mul ((flux_cont e x i).comp (continuous_id.prodMk continuous_const))))
    (fun U => (wave_norm _).le) (fun U V h => ?_)
  rw [flux_support e x i a h]

lemma wave_shift (d : NoSelf N) (h : src i = x ∨ dst i = x)
    (β t : ℝ) (b : Sample N) :
    shiftFactor e x β t b 0 i * (Real.exp (-Charge.fee β t) : ℂ) =
      wave (β * Real.sinh t * flux e x i b) * damp (Charge.fee β t) (slot e i) b.1 := by
  rw [wave,shiftFactor,damp,Complex.ofReal_exp,Complex.ofReal_exp,
    ← Complex.exp_add,← Complex.exp_add]
  apply congrArg Complex.exp
  have r : (Charge.spot e x t b 0 i).re = Real.cosh t *
      (1-mark true (slot e i) b.1) := by
    rw [Charge.spot,deformed_re x i (d i),if_pos h,tag,sub_sub_cancel]
    rfl
  have z : Charge.spot e x 0 b 0 i = ((1-mark true (slot e i) b.1:ℝ) : ℂ) := by
    rw [Charge.spot,deformed_zero x i (d i),tag,sub_sub_cancel]
    rfl
  rw [z]
  apply Complex.ext <;> simp [r,spot_im,angle,Charge.fee,-Complex.ofReal_sinh] <;> ring

#print axioms wave_add
#print axioms local_wave
#print axioms wave_shift

end Pulse
end YMCS.Torus.WilsonLoop.Time
