import HighTails
/-!
# Factor the seam-twisted covariant shift and identify its commutator
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

lemma diag_mul (g h : Frames N) :
    Torus.diagonal g * Torus.diagonal h = Torus.diagonal (g*h) := by
  apply cells
  intro x y s t
  rw [diagonal_left,diagonal_cell,diagonal_cell]
  split
  · rfl
  · rw [Matrix.mul_zero]

lemma diag_unit (g : Frames N) : Torus.diagonal g ∈ unitary (Kernel N) := by
  have e : Torus.diagonal g * star (Torus.diagonal g) = 1 := by
    rw [star_eq_conjTranspose,diagonal_star,diagonal_inverse]
  exact ⟨mul_eq_one_comm.mp e,e⟩

def layer (U : Field N) (i : Axis) : Frames N := fun x => U (x,i)

lemma flight_decomp (U : Field N) (i : Axis) :
    flight U i = Torus.diagonal (layer U i) * trans N i := by
  have f : flight U i * star (trans N i) = Torus.diagonal (layer U i) := by
    ext ⟨x,c,s⟩ ⟨y,d,t⟩
    rw [WilsonFree.right]
    have h : Torus.step x i = Torus.step y i ↔ x = y := add_left_inj _
    simp only [flight,move,Torus.shift,Torus.diagonal,of_apply,h,layer]
    by_cases b : x = y
    · subst y
      by_cases e : s = t
      · simp [e,mul_right_comm (seam x i),sign_sq]
      · simp [e]
    · simp [b]
  rw [← f,Matrix.mul_assoc,(trans_unitary N i).1,Matrix.mul_one]

lemma flight_unit (U : Field N) (i : Axis) : flight U i ∈ unitary (Kernel N) := by
  rw [flight_decomp]
  exact (unitary _).mul_mem (diag_unit _) (trans_unitary _ _)

lemma propagated (i : Axis) (g : Frames N) : trans N i * Torus.diagonal g =
    Torus.diagonal (fun x => g (Torus.step x i)) * trans N i := by
  have s : trans N i * Torus.diagonal g * star (trans N i) =
      Torus.diagonal (fun x => g (Torus.step x i)) := by
    ext ⟨x,c,s⟩ ⟨y,d,t⟩
    rw [WilsonFree.right,WilsonFree.left]
    have h : Torus.step x i = Torus.step y i ↔ x = y := add_left_inj _
    simp only [Torus.diagonal,move,of_apply,h]
    by_cases b : x = y
    · subst y
      rw [mul_right_comm (seam x i),sign_sq,one_mul]
    · simp [b]
  rw [← s,Matrix.mul_assoc _ (star _),(trans_unitary N i).1,Matrix.mul_one]

lemma flight_pair (U : Field N) (i j : Axis) :
    flight U i * flight U j =
      Torus.diagonal (fun x => face U x i j) * (flight U j * flight U i) := by
  have two (a b : Axis) : flight U a * flight U b =
      Torus.diagonal (layer U a * (fun x => layer U b (Torus.step x a))) * (trans N a * trans N b) := by
    rw [flight_decomp,flight_decomp,Matrix.mul_assoc,← Matrix.mul_assoc (trans _ a),
      propagated,Matrix.mul_assoc (Torus.diagonal _),← diag_mul,Matrix.mul_assoc]
  rw [two,two j i,← Matrix.mul_assoc _ (Torus.diagonal _),diag_mul,(trans_comm N i j).eq]
  congr 2
  funext x
  simp only [Pi.mul_apply,layer,face]
  group

end LocalDet

#print axioms LocalDet.diag_mul
#print axioms LocalDet.diag_unit
#print axioms LocalDet.flight_decomp
#print axioms LocalDet.flight_unit
#print axioms LocalDet.propagated
#print axioms LocalDet.flight_pair

end FiveBox
end YMCS.Marked.FiniteLevel
