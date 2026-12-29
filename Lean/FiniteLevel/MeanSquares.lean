import MeanLinks
/-!
# Every ordered elementary square has the price of a single spatial plaquette
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable (e : (N 2).val = Wall.twice d + 1) (a : Ready N β (l:ℤ) 0 0)

def law (e : (N 2).val = Wall.twice d + 1) (a : Ready N β (l:ℤ) 0 0) :
    Measure (Plane.Links N) := marginal e l β a.even a.beta.le

instance lawProb : IsProbabilityMeasure (law e a) := by unfold law; infer_instance

abbrev faceCost (e : (N 2).val = Wall.twice d + 1) (a : Ready N β (l:ℤ) 0 0)
    (x : Site N) (i j : Dir) :=
  (randomLinks N).plaquette (metric (law e a)) x i j

lemma symmetric (x : Site N) (i j : Dir) :
    faceCost e a x i j = faceCost e a x j i := swap _ _ _

lemma face_xy (x : Site N) : (faceCost e a x (0,false) (1,false))^2 ≤ 2 * motion β 4 := by
  let C := Spatial.box (x 0,x 1) 1 1
  have y : C.word.length ≤ 4 := (box_length (x 0,x 1) 1 1).le
  have z := defect_integral d e l a C (box_balanced _ _ _) y
  unfold faceCost
  rw [forward]
  refine le_trans (le_of_eq ?_) z
  apply integral_congr_ae
  filter_upwards with X
  rw [square_wall,wilson_norm]
  exact congrArg (fun r : ℝ => 2*(1-r)) (C.half (Spatial.fill X)).symm

include e a in
lemma pos_motion : 0 ≤ 2 * motion β 4 :=
  (sq_nonneg _).trans (face_xy e a 0)

set_option maxHeartbeats 650000 in
lemma ordered (x : Site N) (i j : Axis) :
    faceCost e a x (i,false) (j,false) ≤ Real.sqrt (2 * motion β 4) := by
  have diag (k : Axis) : faceCost e a x (k,false) (k,false) ≤ Real.sqrt (2 * motion β 4) := by
    rw [faceCost,Links.plaquette,InvariantDistance.zero]
    exact Real.sqrt_nonneg _
  have xy : faceCost e a x (0,false) (1,false) ≤ Real.sqrt (2 * motion β 4) :=
    le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (face_xy e a x)))
  have side (k : Axis) : faceCost e a x (k,false) (2,false) ≤ Real.sqrt (2 * motion β 4) := by
    have v : (faceCost e a x (k,false) (2,false))^2 = 0 := by
      rw [faceCost,forward]
      simp [time_face]
    rw [sq_eq_zero_iff.mp v]
    exact Real.sqrt_nonneg _
  have cases₀ : ∀ i j : Axis, i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ j=2 ∨ i=2 := by decide
  rcases cases₀ i j with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | rfl | rfl
  · exact diag _
  · exact xy
  · rw [symmetric]; exact xy
  · exact side _
  · rw [symmetric]; exact side _

lemma all_faces (x : Site N) (a₁ a₂ : Dir) :
    faceCost e a x a₁ a₂ ≤ Real.sqrt (2 * motion β 4) := by
  rcases a₁ with ⟨i,s⟩
  rcases a₂ with ⟨j,t⟩
  have r (k : Axis) : (k,true) = (randomLinks N).rev (k,false) := rfl
  cases s <;> cases t
  · exact ordered e a x _ _
  · rw [symmetric,faceCost,r j,Links.flip]
    exact ordered e a _ _ _
  · rw [faceCost,r i,Links.flip]
    exact ordered e a _ _ _
  · rw [faceCost,r i,Links.flip,r j,Links.flip]
    exact ordered e a _ _ _

#print axioms symmetric
#print axioms face_xy
#print axioms pos_motion
#print axioms ordered
#print axioms all_faces

end YMCS.Torus.WilsonLoop.Average
