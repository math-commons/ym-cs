import LoopTimeChargeProbeDecay
/-!
# The fundamental trace is itself a bounded positive-type probe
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

def bare (x : Base N) (g : Line N) : ℂ := (g x).val.trace/2

lemma bare_pos (x : Base N) : PositiveType (bare x) := by
  refine ⟨Color × Color × Color,inferInstance,
    fun i g => (g x).val i.1 i.2.1 / 2,
    fun _ => ((continuous_apply _).subtype_val.matrix_elem _ _).div_const _,?_⟩
  intro a b
  change ((b x).val * (a x).valᴴ).trace/2 = _
  rw [trace,Finset.sum_div,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,Finset.sum_div,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two,conjTranspose_apply,Complex.star_def,map_div₀,map_ofNat]
  ring

lemma bare_bound (x : Base N) (g : Line N) : ‖bare x g‖ ≤ 1 := by
  rw [bare,norm_div,show ‖(2:ℂ)‖ = 2 by simp,div_le_iff₀ (by norm_num),
    trace,Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (entry_le (g x).property _ _)
    (entry_le (g x).property _ _)).trans (by norm_num))

end Charge

#print axioms Charge.bare_pos
#print axioms Charge.bare_bound

end YMCS.Torus.WilsonLoop.Time
