import CellTile
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Plane
open WilsonSlice
variable {N : Shape} {n : ℕ}

open Vacuum.Forest.Coupling
variable (e : (N 2).val = n+1)

lemma area_face (β : ℝ) (j : ℕ) (U : Field N) (t : Fin (n+1)) :
    area β j (links e U t) =
      ∏ x : Base N, plaquette β j (face U (point e (x,t)) 0 1) := by
  apply prod_congr rfl
  intro x _
  have a : (0 : Axis) = (0 : Fin 2).castSucc := rfl
  have b : (1 : Axis) = (1 : Fin 2).castSucc := rfl
  rw [a,b,face,point_space,point_space]
  rfl

lemma one_face (β : ℝ) (j : ℕ) (U : Field N) (x : Site N) :
    (∏ i : Axis, plaquette β j (face U x (i+1) (i+2))) =
    (∏ i : Fin 2, plaquette β j (face U x 2 i.castSucc)) *
      plaquette β j (face U x 0 1) := by
  let w (i k : Axis) := plaquette β j (face U x i k)
  rw [Fin.prod_univ_succ,Fin.prod_univ_two, Fin.prod_univ_two]
  change w 1 2 * (w 2 0 * w 0 1) = (w 2 0 * w 2 1) * w 0 1
  have a : w 1 2 = w 2 1 := face_reverse _ _ _ _ _ _
  rw [a,mul_left_comm,← mul_assoc]

theorem all_faces (β : ℝ) (j : ℕ) (U : Field N) :
    (polynomial β j U : ℂ) =
    ∏ t, tile β j (links e U (finRotate _ t)) (links e U t) (line e U t) *
      (area β j (links e U t) : ℂ) := by
  rw [polynomial,← (point e).prod_comp, Fintype.prod_prod_type,prod_comm]
  simp only [one_face,Complex.ofReal_mul,Complex.ofReal_prod,tile,bond,
    Fintype.prod_prod_type,area_face,← prod_mul_distrib,tile_face]

end Plane

end Bridge

end
end YMCS.Torus
