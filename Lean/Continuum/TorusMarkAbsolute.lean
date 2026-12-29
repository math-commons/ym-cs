import TorusMarkProduct
import UniformPlaquettes
/-! A common positive-kernel estimate for the full variation on a restricted set, preserving the phase cost. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


open Torus.Vacuum.Forest

def mass (N : Shape) (f : Field N → ℝ) := ∫ U, f U ∂prior N

def absolute (β : ℝ) (k : ℤ) (E : Set (Field N)) :=
  ∫ U in E, ‖density β k U‖ ∂prior N

def majorant (N : Shape) (β : ℝ) (k : ℤ) :=
  Real.sqrt (mass N (Torus.gauge β) * mass N (paired β k))

lemma absolute_nn (β : ℝ) (k : ℤ) (E : Set (Field N)) :
    0 ≤ absolute β k E :=
  integral_nonneg fun _ => norm_nonneg _

theorem absolute_pair (β : ℝ) (k : ℤ) (E : Set (Field N)) :
    absolute β k E ^ 2 ≤
      (∫ U in E, Torus.gauge β U ∂prior N) * (∫ U in E, paired β k U ∂prior N) := by
  have ig := (gauge_integrable (N:=N) β).integrableOn (s:=E)
  have ip := (paired_integrable (N:=N) β k).integrableOn (s:=E)
  have ia := (density_integrable (N:=N) β k).norm.integrableOn (s:=E)
  unfold absolute
  refine Torus.quadratic (integral_nonneg (fun U => (gauge_pos _ U).le))
    (integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro r
  rw [← integral_const_mul,← integral_const_mul,← integral_add (ig.const_mul _) ip]
  apply integral_mono (ia.const_mul _) ((ig.const_mul _).add ip)
  intro U
  simp only [density,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (gauge_pos β U),Pi.add_apply,paired]
  linarith [mul_nonneg (gauge_pos β U).le (sq_nonneg (r-‖determinant k U‖))]

end YMCS.Marked.Stencil
end
