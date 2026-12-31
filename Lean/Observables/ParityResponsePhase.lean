import ParityResponseGrowth
import ParityHighBudget
/-!
# Radial bounds for the effective phase and every recorded input

The effective phase need not be the bare Wilson kernel. The source
bound is applied at this very step, after all earlier integrations.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0)
open Bare Response
variable {a : PairStep.Inherited s} (v : Resolution a)
open Sparse YMCS.Conditioned

include v in
lemma contains_unit : 1 ≤ s.p.ε / s.ε := by
  rw [← v.width,← v.temp]
  exact (le_div_iff₀ v.P.tp).mpr (by simpa using v.P.td)

include v in
theorem phase_growth : Growth (law_colourForm s T) (owners s) 1 := by
  refine homogeneous_bound (Nat.cast_nonneg _) ?_ ?_ ?_
  · unfold law_colourForm
    fun_prop
  · intro t X
    simp only [law_colourForm,mul_sum,Pi.smul_apply,WithLp.ofLp_smul,smul_eq_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
    ring
  intro X b
  have h : pulse univ X := ⟨b,fun j k => (k (mem_univ j)).elim⟩
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let c := TwoFields.corners s.l s.M
  have old := TwoFields.joint_row s.p.s₂ c v.G v.anchor v.ok.toTuning
  rw [← law_colour_read v T X (pulse_radius v X h),kernel_eq v T X (pulse_radius v X h)]
  exact (Complex.abs_im_le_norm _).trans
    (quadratic_unit _ _ _ X h (BoundMarks.vacuum_bound s.p.s₂ c) old)

include v in
theorem both_mark (j : Fin 2) :
    Growth (evenPart s T (s.φ j)) (s.w j) 1 ∧ Growth (oddPartAt s T (s.φ j)) (s.w j) 1 :=
  coefficient_growth T v.pair j (s.wp j) (contains_unit v)

include v in
theorem both_bond :
    Growth (evenPart s T (a.field 0)) (a.w 0) 1 ∧ Growth (oddPartAt s T (a.field 0)) (a.w 0) 1 :=
  coefficient_growth T v.carry 0 (a.wp 0) (contains_unit v)

#print axioms phase_growth
#print axioms both_mark
#print axioms both_bond
end YMCS.Torus.ParityClover.Flow
end
