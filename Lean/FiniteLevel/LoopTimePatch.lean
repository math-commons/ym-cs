import LoopTimeOS
import MeanReroute
import ScreenLimit
/-!
# Pointwise control of a spatial deformation on every admitted time slice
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

open scoped Matrix.Norms.L2Operator
open Average MomentCap
variable {β r : ℝ} {k : ℤ} {m n : ℕ}

def point (X : Plane.Links N) : InvariantDistance (States N) where
  d f g := op.d (f X) (g X)
  zero _ := op.zero _
  triangle _ _ _ := op.triangle _ _ _
  left _ _ _ := op.left _ _ _
  right _ _ _ := op.right _ _ _

lemma symmetric_point (X : Plane.Links N) (f g : States N) :
    (point X).d f g = (point X).d g f := norm_sub_rev _ _

lemma flat_face (U : Field N) (t : Stamp N) (x : Site N) :
    face (Spatial.fill (slice t U)) x 0 1 = face U (Plane.join (x 0,x 1) t) 0 1 := by
  have a : Plane.join (N:=N) (x 0,x 1) t + Pi.single 0 1 = Plane.join (x 0+1,x 1) t := by
    funext i
    fin_cases i <;> simp [Plane.join]
  have b : Plane.join (N:=N) (x 0,x 1) t + Pi.single 1 1 = Plane.join (x 0,x 1+1) t := by
    funext i
    fin_cases i <;> simp [Plane.join]
  simp [face,Spatial.fill,slice,Torus.step,a,b]

abbrev localArea (X : Plane.Links N) (x : Site N) (i j : Dir) :=
  (randomLinks N).plaquette (point X) x i j

lemma forward_area (X : Plane.Links N) (x : Site N) (i j : Axis) :
    localArea X x (i,false) (j,false) = ‖(face (Spatial.fill X) x i j).val-1‖ :=
  forward_face _ _ _ _

set_option maxHeartbeats 500000 in
lemma positive_face {U : Field N} (h : 0 < r) (a : admitted r U ≠ 0)
    (t : Stamp N) (x : Site N) (i j : Axis) :
    localArea (slice t U) x (i,false) (j,false) ≤ Real.sqrt (4*r) := by
  let X := slice t U
  have diag (k : Axis) : localArea X x (k,false) (k,false) ≤ Real.sqrt (4*r) := by
    rw [localArea,Links.plaquette,InvariantDistance.zero]
    exact Real.sqrt_nonneg _
  have side (k : Axis) : localArea X x (k,false) (2,false) ≤ Real.sqrt (4*r) := by
    rw [forward_area,time_face]
    exact Real.sqrt_nonneg _
  have e : localArea X x (0,false) (1,false) ≤ Real.sqrt (4*r) := by
    rw [forward_area,flat_face]
    exact (admitted_cap h (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]) a).2 _ _ _
  have cases₀ : ∀ i j : Axis, i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ j=2 ∨ i=2 := by decide
  rcases cases₀ i j with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | rfl | rfl
  · exact diag _
  · exact e
  · rw [localArea,Links.plaquette,symmetric_point]; exact e
  · exact side _
  · rw [localArea,Links.plaquette,symmetric_point]; exact side _

lemma area_side {U : Field N} (h : 0 < r) (a : admitted r U ≠ 0)
    (t : Stamp N) (x : Site N) (p q : Dir) :
    localArea (slice t U) x p q ≤ Real.sqrt (4*r) := by
  rcases p with ⟨i,s⟩
  rcases q with ⟨j,b⟩
  have z (k : Axis) : (k,true) = (randomLinks N).rev (k,false) := rfl
  have y (p q) : localArea (slice t U) x p q = localArea (slice t U) x q p :=
    symmetric_point _ _ _
  cases s <;> cases b
  · exact positive_face h a t _ _ _
  · rw [y,localArea,z j,Links.flip]
    exact positive_face h a t _ _ _
  · rw [localArea,z i,Links.flip]
    exact positive_face h a t _ _ _
  · rw [localArea,z i,Links.flip,z j,Links.flip]
    exact positive_face h a t _ _ _

#print axioms symmetric_point
#print axioms flat_face
#print axioms forward_area
#print axioms positive_face
#print axioms area_side

end YMCS.Torus.WilsonLoop.Time
