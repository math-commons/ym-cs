import SchurTangent
/-!
# The derivative of the selected compact branch gives the low minimizer
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))

def lowLift : Fields M →+ Fields (fine l M) :=
  AddMonoidHom.mk' (fun y => filled (response B (asSpace y))) (by
    intro x y
    rw [asSpace_add,map_add,filled_add])

theorem low_tree (y : Fields M) : lowLift B y ∈ tree l M := filled_tree _

theorem join_vel (y : Fields M) (X : Space2 l M) :
    joined l M β τ C y (filled X) = vacuumQ l M β τ C (vel (asSpace y)) X := by
  simp only [joined,vacuumQ,joint,angle_filled,angle_asSpace y]

theorem join_null (X : Space2 l M) :
    joined l M β τ C 0 (filled X) = vacuumQ l M β τ C 0 X := by
  have e (i : Axis) : Vacuum.components (0 : Tangent M) i = 0 := by
    funext x j
    fin_cases i <;> simp [Vacuum.components,color]
  simp only [joined, vacuumQ, joint, angle_zero, angle_filled, e]

include old in
lemma solved_history : Schur.History (fine l M) β C := (tower_properties (data old).2.1).1

include old ht in
theorem low_cost (y : Fields M) :
    joined l M β τ C y (lowLift B y) = metric (β/l.val) (Schur.step l M τ C) y y := by
  have r := solved_history old
  refine le_antisymm ?_ (joined_low r ht _ _)
  obtain ⟨u,s,t⟩ := joined_center r ht y
  rw [← t]
  let X := restrictFree l M (asSpace u)
  have e : filled X = u := filled_onto s
  change joined l M β τ C y (filled (response B (asSpace y))) ≤ _
  rw [← e,join_vel,join_vel]
  exact actual_minimum B old ht _ X

#print axioms low_tree
#print axioms join_vel
#print axioms join_null
#print axioms solved_history
#print axioms low_cost

end YMCS.Curvature.Block
