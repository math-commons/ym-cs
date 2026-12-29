import WallFace
/-!
# Identify the full clipped gauge factor on the periodic spatial slices
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane Vacuum Vacuum.Comparison
variable {N : Shape} {n : ℕ}

variable (e : (N 2).val = n+1) (β r : ℝ)

lemma site_face (U : Field N) (t : Fin (n+1)) :
    onSlice β r (links e U t) =
      ∏ x : Base N, price β r (face U (point e (x,t)) 0 1) := by
  apply prod_congr rfl
  intro x _
  have a : (0 : Axis) = (0 : Fin 2).castSucc := rfl
  have b : (1 : Axis) = (1 : Fin 2).castSucc := rfl
  rw [a,b,face,point_space,point_space]
  rfl

lemma line_face (U : Field N) (t : Fin (n+1)) :
    across β r (links e U (finRotate _ t)) (links e U t) (line e U t) =
      ∏ x : Base N, ∏ i : Fin 2, price β r (face U (point e (x,t)) 2 i.castSucc) := by
  rw [across,Fintype.prod_prod_type]
  simp only [face,point_space,point_time,Plane.line,Plane.links]

lemma gather (U : Field N) (x : Site N) :
    (∏ i : Axis, price β r (face U x (i+1) (i+2))) =
    (∏ i : Fin 2, price β r (face U x 2 i.castSucc)) *
      price β r (face U x 0 1) := by
  let w (i k : Axis) := price β r (face U x i k)
  rw [Fin.prod_univ_succ,Fin.prod_univ_two,Fin.prod_univ_two]
  change w 1 2 * (w 2 0 * w 0 1) = (w 2 0 * w 2 1) * w 0 1
  have a : w 1 2 = w 2 1 := by
    unfold w
    rw [← Decimation.face_inv U x 2 1,price_inv]
  rw [a,mul_left_comm,← mul_assoc]

lemma clipped (U : Field N) :
    Torus.gauge β U * SiteCut.admitted r U =
      ∏ x, ∏ i : Axis, price β r (face U x (i+1) (i+2)) := by
  rw [SiteCut.gauge_product,SiteCut.admitted]
  simp only [SiteCut.product,SiteCut.atMark,↓reduceIte,← prod_mul_distrib,Fintype.prod_prod_type]
  rfl

include e in
theorem all_prices (U : Field N) :
    Torus.gauge β U * SiteCut.admitted r U =
    ∏ t, across β r (links e U (finRotate _ t)) (links e U t) (line e U t) *
      onSlice β r (links e U t) := by
  rw [clipped,← (point e).prod_comp,Fintype.prod_prod_type,Finset.prod_comm]
  simp only [site_face,line_face,← prod_mul_distrib,gather]

#print axioms site_face
#print axioms line_face
#print axioms gather
#print axioms clipped
#print axioms all_prices

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
