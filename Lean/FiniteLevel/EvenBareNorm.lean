import EvenBareUniform
/-!
# Identifying the plaquette domain with the operator norm cap
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}

open LocalDet Vacuum.Forest
namespace Positive
variable {β t r D : ℝ} {k : ℤ} {a : ℝ → ℝ}


open Vacuum Vacuum.Comparison
open scoped Matrix.Norms.L2Operator

lemma marked_defect {r : ℝ} {U : Field N} (u : 0 ≤ r) (v : U ∈ small N r)
    (x : Site N) (i j : Axis) : defect (face U x i j) ≤ 2*r := by
  have h (z : Axis) : defect (face U x (z+1) (z+2)) ≤ 2*r := by
    exact v (x,z)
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

theorem norm_cap {s : ℝ} (h : 0 ≤ s) :
    small N (s^2/4) = {U : Field N | Cap s U} := by
  ext U
  constructor
  · intro v
    refine ⟨h,fun x i j => ?_⟩
    apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) h
    rw [wilson_norm]
    change 2 * defect _ ≤ _
    linarith only [marked_defect (by positivity) v x i j]
  intro v e
  have a := pow_le_pow_left₀ (norm_nonneg _) (v.2 e.1 (e.2+1) (e.2+2)) 2
  rw [wilson_norm] at a
  change 2 * mark true e U ≤ s^2 at a
  linarith only [a]

theorem measurable_cap {s : ℝ} (h : 0 ≤ s) :
    MeasurableSet {U : Field N | Cap s U} := by
  rw [← norm_cap h]
  exact (closed _ _).measurableSet

end Positive

#print axioms Positive.marked_defect
#print axioms Positive.norm_cap
#print axioms Positive.measurable_cap

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
