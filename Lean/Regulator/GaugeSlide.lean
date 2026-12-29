import GaugePaths
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

open Real

lemma route_insert (a : Box) (i : Axis) :
    ∃ p q, route a = p ++ q ∧ route (a + tick i) = p ++ (i,false) :: q := by
  fin_cases i
  · refine ⟨[],route a,rfl,?_⟩
    simp [route,ordered,axisWord,tick,List.replicate_succ]
  · refine ⟨axisWord 0 (a 0) 0,axisWord 1 (a 1) 0 ++ axisWord 2 (a 2) 0,?_,?_⟩ <;>
      simp [route,ordered,axisWord,tick,List.replicate_succ]
  · refine ⟨axisWord 0 (a 0) 0 ++ axisWord 1 (a 1) 0,axisWord 2 (a 2) 0,?_,?_⟩ <;>
      simp [route,ordered,axisWord,tick,List.replicate_succ]

lemma square_cost (f : flat r U) (x : Site M) (n : ℕ) :
    (links U).localBound op x n (√(2*r)) := by
  apply local_squares
  intro w _ i j
  apply Real.le_sqrt (norm_nonneg _) (by have := (db _).trans (f x i j); positivity) |>.mpr
  rw [wilson_norm]
  exact mul_le_mul_of_nonneg_left (f _ _ _) (by norm_num)

/-- An additional edge requires a strip of squares, even at a seam
of the underlying torus. -/
lemma slide (f : flat r U) (x : Site M) (a : Box) (i : Axis) :
    op.d ((links U).along x (route a ++ [(i,false)]))
      ((links U).along x (route (a+tick i))) ≤ (route a).length * √(2*r) := by
  obtain ⟨p,q,e,l⟩ := route_insert a i
  rw [e,l,List.append_assoc,Links.join,Links.join _ _ p,op.left,deq,dist_comm,← deq]
  have j := (links U).move op ((links U).endAt x p) (i,false) q [] (square_cost U f _ _)
  rw [List.append_nil] at j
  refine j.trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  simp

end
end YMCS.Torus.GaugeCover
