import CapLog
/-!
# A continuous plaquette cutoff supported on fields satisfying the Wilson singular bound
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

open Vacuum Vacuum.Comparison LocalDet
open scoped Matrix.Norms.L2Operator

def ramp (r x : ℝ) := max 0 (min 1 ((x-r)/r))

lemma ramp_bad {r : ℝ} (u : 0 < r) : Bad (ramp r) r := by
  refine ⟨by unfold ramp; fun_prop, fun x => le_max_left _ _,
    fun x => max_le zero_le_one (min_le_left _ _),fun x b =>
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr b.le) u.le))⟩

lemma ramp_one {r x : ℝ} (u : 0 < r) (h : 2*r ≤ x) : ramp r x = 1 := by
  have a : 1 ≤ (x-r)/r := (le_div_iff₀ u).mpr (by linarith)
  rw [ramp,min_eq_left a,max_eq_right zero_le_one]

def admitted (r : ℝ) (U : Field N) := ∏ e, (1 - ramp r (mark true e U))

lemma face_defect {r : ℝ} {U : Field N} (u : 0 < r) (v : admitted r U ≠ 0)
    (x : Site N) (i j : Axis) : defect (face U x i j) ≤ 2*r := by
  have h (z : Axis) : defect (face U x (z+1) (z+2)) ≤ 2*r := by
    by_contra! a
    exact v (prod_eq_zero (mem_univ (x,z)) (sub_eq_zero.mpr (ramp_one u a.le).symm))
  by_cases p : i = j
  · subst j
    rw [show face U x i i = 1 by unfold face; group]
    norm_num [defect,Matrix.trace_fin_two]
    positivity
  have e : ∀ i j : Axis, i ≠ j →
      ∃ z : Axis, (i = z+1 ∧ j = z+2) ∨ (j = z+1 ∧ i = z+2) := by decide
  obtain ⟨z,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := e i j p
  · exact h z
  · rw [← Decimation.face_inv U x (z+1) (z+2),inverse_charge]
    exact h z

theorem admitted_cap {r ε : ℝ} {U : Field N} (u : 0 < r) (p : 0 ≤ ε)
    (b : 4*r ≤ ε^2) (v : admitted r U ≠ 0) : Cap ε U := by
  refine ⟨p,fun x i j => ?_⟩
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) p
  rw [wilson_norm]
  change 2 * defect _ ≤ _
  linarith only [face_defect u v x i j,b]

end SiteCut

#print axioms SiteCut.ramp_bad
#print axioms SiteCut.ramp_one
#print axioms SiteCut.face_defect
#print axioms SiteCut.admitted_cap

end FiveBox
end YMCS.Marked.FiniteLevel
