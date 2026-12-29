import LevelPatchTogether
/-!
# Face control after one prediction and on a small returning representative
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.Noise

open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M : Shape} {r ρ s b a u : ℝ}


def region (M : Shape) (r : ℝ) := {U : Field M | flat r U}

lemma borel (M : Shape) (r : ℝ) : MeasurableSet (region M r) := by
  simp only [region,flat,Set.setOf_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => measurableSet_le
      (defect_continuous.comp (face_continuous _ _ _)).measurable measurable_const

theorem small_faces {U : Field M} (g : Frames M) (h : Small a (rotate g U)) :
    flat ((4*a)^2/2) U := by
  intro x i j
  have c := Forest.face_change (U := (1:Field M)) (V := rotate g U) (s := a)
    (fun e => (h e).le) x i j
  have o : face (1:Field M) x i j = 1 := by simp [Torus.face]
  rw [o,deq (1:SU),dist_self] at c
  have p : op.d (face (rotate g U) x i j) 1 ^ 2 = 2 * defect (face U x i j) := by
    rw [show op.d (face (rotate g U) x i j) 1 ^ 2 =
        2 * defect (face (rotate g U) x i j) from wilson_norm _,face_rotated]
    exact congrArg (fun z : ℂ => 2 * (1-z.re/2))
      (conjugated_trace (g x) (face U x i j).val)
  have k : 0 ≤ op.d (face (rotate g U) x i j) 1 := norm_nonneg _
  nlinarith only [p,k,c]

lemma low {U : Field (fine l M)} {Z : Field M} (h : Z ∉ failure M ρ) :
    LowNoise U (emit l M (U,Z)) ρ := by
  intro e
  simp only [emit,mul_inv_cancel_right]
  exact le_of_not_gt fun t => h ⟨e,t⟩

#print axioms borel
#print axioms small_faces
#print axioms low

end YMCS.Level.Noise
