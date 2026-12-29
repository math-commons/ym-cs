import CellDirac
import CellWeight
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

def src (x : Edge N) := x.1
def dst (x : Edge N) := δ x.2 x.1

def area (β : ℝ) (j : ℕ) (X : Links N) : ℝ :=
  ∏ x : Base N, plaquette β j
    (X (x,0) * X (δ 0 x,1) * (X (δ 1 x,0))⁻¹ * (X (x,1))⁻¹)

def tile (β : ℝ) (j : ℕ) (Y X : Links N) (v : Line N) : ℂ :=
  bond β j Y (rotate src dst v⁻¹ X)

lemma plaquette_reverse (β : ℝ) (j : ℕ) (z : SU) :
    plaquette β j z⁻¹ = plaquette β j z := by
  simp only [plaquette,shiftCost,su_inverse,Complex.conj_re]

lemma face_reverse (β : ℝ) (j : ℕ) (U : Field N) (x : Site N) (i k : Axis) :
    plaquette β j (face U x i k) = plaquette β j (face U x k i) := by
  rw [← plaquette_reverse β j (face U x i k)]
  simp [face,mul_assoc]

lemma area_pos {β : ℝ} (p : 0 ≤ β) (j : ℕ) (X : Links N) : 0 < area β j X :=
  prod_pos fun _ _ => plaquette_pos p _ _

lemma area_cont (β : ℝ) (j : ℕ) : Continuous (area (N := N) β j) := by
  apply continuous_finsetProd
  intro x _
  have q : Continuous (fun X : Links N =>
      X (x,0) * X (δ 0 x,1) * (X (δ 1 x,0))⁻¹ * (X (x,1))⁻¹) := by fun_prop
  have h := Complex.continuous_re.comp q.subtype_val.matrix_trace
  exact continuous_const.mul ((continuous_const.add ((continuous_const.mul
    (continuous_const.add (h.div_const _))).div_const _)).pow j)

variable (e : (N 2).val = n+1)
lemma tile_face (β : ℝ) (j : ℕ) (U : Field N) (t : Fin (n+1)) (x : Base N) (i : Fin 2) :
    plaquette β j (rotate src dst (line e U t)⁻¹ (links e U t) (x,i) *
      (links e U (finRotate _ t) (x,i))⁻¹) =
    plaquette β j (face U (point e (x,t)) 2 i.castSucc) := by
  rw [face_reverse]
  simp only [rotate,src,dst,line,links,Pi.inv_apply,inv_inv,face,point_time,point_space]
  have z (a b c d : SU) :
      ((a⁻¹*b*c)*d⁻¹).val.trace = (b*c*d⁻¹*a⁻¹).val.trace := by
    rw [su_cyclic (b*c*d⁻¹) a⁻¹]
    simp only [mul_assoc]
  simp only [plaquette,shiftCost,z]

end Plane

end Bridge

end
end YMCS.Torus
